"""The I1 weak constraint-relational dialect with words and spatial focus."""

from .canonical import canonical_key, canonical_order_key, canonical_skill, canonical_skill_key, table_key
from .codec import decode, encode
from .pricing import (
    DEFAULT_WEIGHTS, Description, Observation, RankedLoad, cognitive_load,
    preparation, project_events, resolve_caps, resolve_prices,
)
from .runtime import Event, Invocation, Profile, Prompt, RawRecord, RunResult, Term, run
from .syntax import (
    BOOL, LABEL, REF, Box, Clause, Def, EnumDecl, FocusDecl, Guard, GuardKind,
    Library, Op, PublicSignature, Table, TreeDecl, Variant, WordDecl, validate,
)

__all__ = (
    "BOOL", "LABEL", "REF", "DEFAULT_WEIGHTS", "Box", "Clause", "Def", "Description", "EnumDecl",
    "Event", "FocusDecl", "Guard", "GuardKind", "Invocation", "Library", "Observation",
    "Op", "Profile", "Prompt", "PublicSignature", "RankedLoad",
    "RawRecord", "RunResult",
    "Table", "Term", "TreeDecl", "Variant", "WordDecl", "canonical_key",
    "canonical_order_key", "canonical_skill", "canonical_skill_key",
    "cognitive_load", "decode", "encode",
    "preparation", "project_events", "resolve_caps", "resolve_prices", "run",
    "table_key",
    "validate",
)
