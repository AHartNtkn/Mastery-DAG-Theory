"""Decompose a program, do every problem on the pieces, and collect what each piece needs."""
import multiprocessing as mp
import os
from collections import Counter

from board import Board, find_square_args
from decompose import order


def _part(job):
    part, parts = job
    board, make, answer = _job
    count, wrong, uses, steps = Counter(), [], set(), {}
    for n, (q, given, right) in enumerate(make()):
        if n % parts != part:
            continue
        board.run(*given)
        got = answer(board, q, right)
        count[q] += 1
        steps[q] = max(steps.get(q, 0), board.steps)
        if got != right:
            wrong.append((q, given, right, got))
        uses |= board.uses()
    return count, wrong, uses, steps


def study(prog, make, answer):
    """make() gives (question, what is on the board, right answer) for every problem."""
    global _job
    find_square_args(prog)
    board = Board(prog)
    _job = board, make, answer
    parts = os.cpu_count()
    with mp.get_context("fork").Pool(parts) as pool:
        results = pool.map(_part, [(p, parts) for p in range(parts)], 1)
    count, wrong, uses, steps = Counter(), [], set(), {}
    for c, w, u, s in results:
        count += c
        wrong += w
        uses |= u
        for q in s:
            steps[q] = max(steps.get(q, 0), s[q])
    pieces = {n: p for p, n in board.ids.items()}
    return dict(prog=prog, pieces=pieces, uses=uses, count=count, wrong=wrong,
                steps=steps, order=order(uses))
