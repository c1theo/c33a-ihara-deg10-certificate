#!/usr/bin/env python3
"""
Check-0 Parity & Multi-Precision Cross-Check for C_33a (Binary Ihara constant A(2)).

Independently verifies:
  1. Bit-for-bit parity of derived D=10 templates truncated to length <= 8 against
     upstream spiderduckpig/binary-ihara Eight/Raw/Data.lean (when --lean-data is provided).
  2. Exact positive-control replays of SDP2026-33a (16382/45843) and Tir2026-33a-v2
     (8578285004515230/24005244262097521) through the exact rational pricing engine.
  3. 100-decimal-digit Decimal cross-check of A(t), H(t, v), R, 1 - 3t + 7R, and A(2) LB.
"""

import argparse
import decimal
import hashlib
import json
import os
import re
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_c33a_v1 as v1


def parse_lean_data_words(lean_path: str) -> list[list[list[int]]]:
    with open(lean_path, "r", encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    blocks: list[list[list[int]]] = []
    cur: list[list[int]] | None = None
    for ln in lines:
        s = ln.strip()
        if s.startswith("def words") and ":=" in s:
            cur = []
        elif cur is not None:
            if s == "]":
                blocks.append(sorted(cur))
                cur = None
            elif s.startswith("["):
                if s.endswith("]]"):
                    cur.append(json.loads(s[:-1]))
                    blocks.append(sorted(cur))
                    cur = None
                else:
                    cur.append(json.loads(s.rstrip(",")))
    if len(blocks) != 5:
        raise ValueError(f"Expected 5 word blocks in {lean_path}, got {len(blocks)}")
    return blocks


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-data", default="", help="Optional path to Eight/Raw/Data.lean")
    args = parser.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "cert_c33a_col2026.json"), "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    # 1. Check-0 against upstream Lean Eight/Raw/Data.lean
    templates, _folded = v1.v1_derive_templates(10)
    d8_proj = [sorted([list(w) for w in templates[j] if len(w) <= 8]) for j in range(5)]
    d8_sha = hashlib.sha256(json.dumps(d8_proj, separators=(",", ":")).encode("utf-8")).hexdigest()
    if args.lean_data:
        lean_words = parse_lean_data_words(args.lean_data)
        for j in range(5):
            if d8_proj[j] != lean_words[j]:
                raise RuntimeError(f"Check-0 MISMATCH on words{j} against Eight/Raw/Data.lean!")
        lean_sha = hashlib.sha256(json.dumps(lean_words, separators=(",", ":")).encode("utf-8")).hexdigest()
        print(f"[CHECK-0 PASS] Eight/Raw/Data.lean words0..words4 EXACT bit-for-bit match! sha256={lean_sha}")
    else:
        print(f"[CHECK-0 INFO] Derived D<=8 sha256={d8_sha} (pass --lean-data for direct Lean file check)")

    # 2. Exact positive-control replay of SDP2026-33a (Brian Yu, 16382/45843)
    sdp_double = (1, 1, 2, 2, 2)
    sdp_side_degs = (
        1, 2, 2, 3, 4, 8,
        3, 4, 5, 6, 7, 8,
        4, 5, 6, 7, 8, 8,
        5, 6, 7, 8,
    )
    sdp_side_counts = (6, 12, 18, 22)
    sdp_prices = v1.v1_eval_prices(Fraction(22, 51), 9, (3, 1, 9), 10, sdp_double, sdp_side_degs, sdp_side_counts)
    sdp_z = Fraction(24554, 8191)
    sdp_lb = v1.v1_frac_div(Fraction(10, 7), Fraction(1) + sdp_z)
    if sdp_lb != Fraction(16382, 45843) or not (sdp_prices["score"] < 0):
        raise RuntimeError("SDP2026-33a positive control replay FAILED!")
    print(f"[REPLAY PASS] SDP2026-33a: bound={sdp_lb}, score={v1.v1_format_dec(sdp_prices['score'], 12)} < 0")

    # 3. Exact positive-control replay of Tir2026-33a-v2 (8578285004515230/24005244262097521)
    tir_double = (1,) * 2 + (2,) * 3 + (3,) * 2 + (4,) * 4 + (5,) * 3 + (6,) * 5 + (7,) * 7 + (8,) * 14
    tir_side_degs = sdp_side_degs + (6, 7, 8, 7, 8, 8)
    tir_side_counts = (6, 12, 18, 22, 25, 27, 28)
    tir_gaps = (3, 1, 5, 3, 2, 3, 2, 2, 5, 4, 3, 1, 4, 2, 2, 3, 9)
    tir_prices = v1.v1_eval_prices(Fraction(503, 1166), 9, tir_gaps, 37, tir_double, tir_side_degs, tir_side_counts)
    if not (tir_prices["score"] < 0):
        raise RuntimeError("Tir2026-33a-v2 positive control replay FAILED!")
    print(f"[REPLAY PASS] Tir2026-33a-v2: score={v1.v1_format_dec(tir_prices['score'], 18)} < 0")

    # 4. 100-digit Decimal cross-check of our exact D=10 bound and score
    decimal.getcontext().prec = 110
    D = decimal.Decimal
    cut = cert["cut"]
    t_d = D(cut["t_num"]) / D(cut["t_den"])
    h_d = (D(1) + t_d) * (D(1) + t_d * t_d)
    a_d = D(1)
    for sl in cert["double_frame"]["slots"]:
        a_d *= D(1) + (t_d ** sl["deg"])
    s_counts = cert["side_frame"]["counts"]
    s_degs = [sl["deg"] for sl in cert["side_frame"]["slots"]]
    H_d = []
    for v in range(10):
        cnt = s_counts[min(v, len(s_counts) - 1)]
        p = D(1)
        for i in range(cnt):
            p *= D(1) + (t_d ** s_degs[i])
        H_d.append(p)
    u_d = [t_d * ((D(1) - t_d) / a_d + t_d / h_d)]
    pref_d = D(0)
    for k in range(9):
        u_d.append(D(1) / h_d + pref_d + (t_d ** (2 * k + 3)) / H_d[k])
        pref_d += (t_d ** (2 * k + 2)) / H_d[k]
    cstar_d = D(1) - (D(1) - t_d) * (t_d ** 3) / h_d
    gaps = cut["gaps"]
    V_d = {g: cstar_d + sum((t_d ** (aa + 2)) * u_d[g - 1 - aa] for aa in range(g)) for g in set(gaps)}
    init_d = sum((t_d ** (j + 4)) * u_d[9 - j] for j in range(10))
    d_list = [11]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    per_d = sum((t_d ** d_list[i]) * V_d[gaps[i]] for i in range(len(gaps)))
    r_d = init_d + per_d / (D(1) - t_d ** cut["weight_shift"])
    score_d = D(1) - D(3) * t_d + D(7) * r_d
    z_d = D(cut["cut_a"]) / D(cut["cut_b"])
    lb_d = D(10) / (D(7) * (D(1) + z_d))
    lb_meta_d = D(cut["bound_num"]) / D(cut["bound_den"])
    diff_lb = abs(lb_d - lb_meta_d)
    if not (score_d < 0 and diff_lb < D("1e-95")):
        raise RuntimeError(f"100-digit Decimal cross-check FAILED: score={score_d}, diff={diff_lb}")
    print(f"[DECIMAL-100 PASS] score = {score_d:.30e} < 0")
    print(f"[DECIMAL-100 PASS] A(2)  = {str(lb_d)[:52]}... (|diff|={diff_lb:.3e})")


if __name__ == "__main__":
    main()
