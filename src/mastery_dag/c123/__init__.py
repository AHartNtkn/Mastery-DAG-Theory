"""C1 semantics, C2 execution, C3 and C4 discovery, and C5 optimization.

The interpreter takes a public incidence structure and a fixed image. Slice
membership, acceptance and discovery belong to the offline caller.
"""

from . import c1, c2, c3a, c3b, c4, c5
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
from .c4 import (
    I1_TAG,
    SEP_TAG,
    ZX_TAG,
    DecimalDiscovery,
    DecimalSearch,
    EuclidDiscovery,
    ZXDiscovery,
    accepts_separation,
    c4_catalogue,
    digit_fold,
    discover_decimal,
    discover_euclid,
    discover_zx,
    geometry_answer,
    geometry_prompt,
    link_c4,
    powers_of_ten,
    zx_graph,
    zx_structure,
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
    "c1", "c2", "c3a", "c3b", "c4", "c5",
    "MUL_TAG", "ColumnAction", "ColumnFold", "DecisionAtom", "MulDiscovery",
    "MulVerifier", "PrimeDiscovery", "discover_mul", "discover_prime", "mul_slice",
    "prepare_add",
    "I1_TAG", "SEP_TAG", "ZX_TAG", "DecimalDiscovery", "DecimalSearch",
    "EuclidDiscovery", "ZXDiscovery", "accepts_separation", "c4_catalogue", "digit_fold",
    "discover_decimal", "discover_euclid", "discover_zx", "geometry_answer", "geometry_prompt",
    "link_c4", "powers_of_ten", "zx_graph", "zx_structure",
    "ArithmeticProfile", "Catalogue", "Design", "OracleResult", "Overload",
    "ReplayProfile", "Schedule", "SolveResult", "arithmetic_catalogue", "arithmetic_profile",
    "brute_force_orders", "scale_catalogue", "solve_mastery_dag", "synthetic_catalogue",
]
