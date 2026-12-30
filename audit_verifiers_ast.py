#!/usr/bin/env python3
"""
Strict AST auditor for verify_c33a_v1.py and verify_c33a_v2.py.

Verifies:
  1. Zero float literals (ast.Constant with float/complex).
  2. Zero float() / complex() calls or .float() attribute calls.
  3. Zero true-division (ast.Div) operators anywhere in the AST.
  4. Zero ast.Assert statements (so `python -O` cannot skip any check).
  5. Zero banned numeric/external imports (math, cmath, numpy, scipy, mpmath, decimal, random, etc.).
  6. Zero shared non-`main` top-level function/class names between V1 and V2 (structural orthogonality).
  7. Verify V2 does not even import `fractions`.
"""

import ast
from pathlib import Path
import sys


BANNED_IMPORTS = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics",
    "random", "sympy", "torch", "jax", "numba", "ctypes", "subprocess",
})


def audit_file(path: Path, forbid_fractions: bool = False) -> set[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    errors: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path.name}:{node.lineno}: float/complex literal {node.value!r}")
        if isinstance(node, ast.Div):
            errors.append(f"{path.name}:{getattr(node, 'lineno', '?')}: ast.Div (/) operator forbidden")
        if isinstance(node, ast.Assert):
            errors.append(f"{path.name}:{node.lineno}: ast.Assert statement forbidden")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex", "eval", "exec"):
                errors.append(f"{path.name}:{node.lineno}: forbidden call {node.func.id}()")
            if isinstance(node.func, ast.Attribute) and node.func.attr in ("float", "complex"):
                errors.append(f"{path.name}:{node.lineno}: forbidden attribute call .{node.func.attr}()")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in BANNED_IMPORTS or (forbid_fractions and root_mod == "fractions"):
                    errors.append(f"{path.name}:{node.lineno}: banned import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root_mod = node.module.split(".")[0]
            if root_mod in BANNED_IMPORTS or (forbid_fractions and root_mod == "fractions"):
                errors.append(f"{path.name}:{node.lineno}: banned from-import {node.module}")

    if errors:
        raise RuntimeError("AST audit failed:\n  " + "\n  ".join(errors))

    top_defs: set[str] = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name != "main":
                top_defs.add(node.name)
    return top_defs


def main() -> None:
    root = Path(__file__).resolve().parent
    v1_path = root / "verify_c33a_v1.py"
    v2_path = root / "verify_c33a_v2.py"
    d1 = audit_file(v1_path, forbid_fractions=False)
    d2 = audit_file(v2_path, forbid_fractions=True)
    shared = d1 & d2
    if shared:
        raise RuntimeError(f"Shared non-main definitions between V1 and V2: {sorted(shared)}")
    print(f"[AST PASS] {v1_path.name}: 0 floats, 0 ast.Div, 0 asserts, 0 banned imports ({len(d1)} helpers)")
    print(f"[AST PASS] {v2_path.name}: 0 floats, 0 ast.Div, 0 asserts, 0 fractions/banned imports ({len(d2)} helpers)")
    print(f"[AST PASS] V1/V2 non-main shared helper names: 0 (100% disjoint)")


if __name__ == "__main__":
    main()
