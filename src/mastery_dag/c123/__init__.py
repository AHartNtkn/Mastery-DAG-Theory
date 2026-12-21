"""C1 offline semantics, C2 execution, C3 skill discovery, and C5 optimization.

The interpreter takes a public incidence structure and a fixed image. Slice
membership, acceptance and discovery belong to the offline caller.
"""

from . import c1, c2, c3a, c3b, c5
from .c3b import (
    MUL_TAG,
    ColumnAction,
    ColumnFold,
    DecisionAtom,
    MulDiscovery,
    MulVerifier,
    PrimeDiscovery,
    discover_mul,
    discover_prime,
    mul_slice,
    prepare_add,
)
from .c5 import (
    ArithmeticProfile,
    Catalogue,
    Design,
    OracleResult,
    Overload,
    ReplayProfile,
    Schedule,
    SolveResult,
    arithmetic_catalogue,
    arithmetic_profile,
    brute_force_orders,
    scale_catalogue,
    solve_mastery_dag,
    synthetic_catalogue,
)

__all__ = [
    "c1", "c2", "c3a", "c3b", "c5",
    "MUL_TAG", "ColumnAction", "ColumnFold", "DecisionAtom", "MulDiscovery",
    "MulVerifier", "PrimeDiscovery", "discover_mul", "discover_prime", "mul_slice",
    "prepare_add",
    "ArithmeticProfile", "Catalogue", "Design", "OracleResult", "Overload",
    "ReplayProfile", "Schedule", "SolveResult", "arithmetic_catalogue", "arithmetic_profile",
    "brute_force_orders", "scale_catalogue", "solve_mastery_dag", "synthetic_catalogue",
]
