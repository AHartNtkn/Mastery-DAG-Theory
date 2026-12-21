"""Count convex cuts in a fixed slice without materializing them."""

from functools import cache
from time import monotonic


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def fixed_slice_counts(certificate, seconds=30):
    """Count cuts and eligible single blocks, prior to any replacement search.

    A single contraction is acyclic precisely when the selected set contains
    every vertex on any path between two of its members.
    """
    index = {old: i for i, (old, _) in enumerate(certificate.vertices)}
    ancestors = []
    successors = [0] * len(index)
    infer = 0
    for i, (_, v) in enumerate(certificate.vertices):
        mask = 0
        for w in v.inputs:
            if w.event >= 0:
                j = index[w.event]
                mask |= (1 << j) | ancestors[j]
        ancestors.append(mask)
        for bit in bits(mask):
            successors[bit.bit_length() - 1] |= 1 << i
        if v.action.op in {"define", "law", "refl", "sym", "trans", "cong", "subst"}:
            if not any(getattr(out, "kind", None) == "name" for out in v.outputs):
                infer |= 1 << i

    def count_for(allowed):
        started = monotonic()
        clauses = set()
        for left in bits(allowed):
            i = left.bit_length() - 1
            for right in bits(successors[i] & allowed):
                j = right.bit_length() - 1
                between = successors[i] & ancestors[j]
                if between & ~allowed:
                    clauses.add((0, left | right))
                else:
                    clauses.update((middle, left | right) for middle in bits(between))

        states = 0

        @cache
        def count(remaining):
            nonlocal states
            states += 1
            if states % 64 == 0 and monotonic() - started > seconds:
                raise TimeoutError
            if not remaining:
                return 1
            used = 0
            occurrences = {}
            forced = None
            for pos, neg in remaining:
                union = pos | neg
                used |= union
                if union.bit_count() == 1:
                    forced = union, bool(pos)
                for bit in bits(union):
                    occurrences[bit] = occurrences.get(bit, 0) + 1

            component = next(iter(occurrences))
            while True:
                expanded = component
                for pos, neg in remaining:
                    row = pos | neg
                    if row & expanded:
                        expanded |= row
                if expanded == component:
                    break
                component = expanded
            if component != used:
                first = tuple(c for c in remaining if (c[0] | c[1]) & component)
                rest = tuple(c for c in remaining if not (c[0] | c[1]) & component)
                return count(first) * count(rest)

            bit, fixed = forced if forced else (max(occurrences, key=occurrences.get), None)
            total = 0
            for value in (False, True) if fixed is None else (fixed,):
                new = set()
                still_used = 0
                for pos, neg in remaining:
                    if (pos if value else neg) & bit:
                        continue
                    row = pos & ~bit, neg & ~bit
                    if row == (0, 0):
                        break
                    still_used |= row[0] | row[1]
                    new.add(row)
                else:
                    free = (used & ~bit & ~still_used).bit_count()
                    total += count(tuple(sorted(new))) << free
            return total

        used = 0
        for pos, neg in clauses:
            used |= pos | neg
        try:
            nonempty = (count(tuple(sorted(clauses))) << (allowed & ~used).bit_count()) - 1
        except TimeoutError:
            nonempty = None
        finally:
            count.cache_clear()
        return {"count": nonempty, "seconds": monotonic() - started, "states": states}

    return {"cuts": count_for((1 << len(index)) - 1), "single_inference_blocks": count_for(infer)}
