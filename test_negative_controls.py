#!/usr/bin/env python3
"""
Hostile 15-case negative-control test suite (NC00..NC14) for BOTH verify_c33a_v1.py
and verify_c33a_v2.py. Every mutation updates dependent metadata cleanly so rejection
occurs on the exact mathematical/algebraic guard intended (checked by keyword).
"""

import copy
from fractions import Fraction
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_c33a_v1 as v1
import verify_c33a_v2 as v2


def recompute_cut_metadata(c: dict) -> None:
    cut = c["cut"]
    p0 = cut["p0"]
    gaps = cut["gaps"]
    P = sum(gaps)
    r = len(gaps)
    cut["period"] = P
    cut["occupied_per_period"] = r
    cut["weight_shift"] = P - r
    pos = [p0]
    for g in gaps[:-1]:
        pos.append(pos[-1] + g)
    if pos[-1] <= P:
        b_un = (1 << P) - 1
        a_un = 3 * b_un - sum(1 << (P - p) for p in pos)
        z = Fraction(a_un, b_un)
        lb = Fraction(10, 7) / (1 + z)
        cut["cut_a"] = z.numerator
        cut["cut_b"] = z.denominator
        cut["bound_num"] = lb.numerator
        cut["bound_den"] = lb.denominator


def build_controls():
    def nc01(c):
        c["double_frame"]["slots"][-1]["probe"][0][0] = (c["double_frame"]["slots"][-1]["probe"][0][0] + 1) % 7

    def nc02(c):
        c["double_frame"]["slots"][0]["expr"] = ["gen", 2]

    def nc03(c):
        c["double_frame"]["slots"][6]["expr"] = copy.deepcopy(c["double_frame"]["slots"][5]["expr"])

    def nc04(c):
        idx = next(i for i, sl in enumerate(c["double_frame"]["slots"]) if sl["deg"] == 9)
        c["double_frame"]["slots"][idx]["probe"][0][-1] = (c["double_frame"]["slots"][idx]["probe"][0][-1] + 1) % 7

    def nc05(c):
        c["side_frame"]["slots"][-1]["probe"][0][0] = (c["side_frame"]["slots"][-1]["probe"][0][0] + 1) % 7

    def nc06(c):
        c["side_frame"]["counts"][7] = c["side_frame"]["counts"][8]

    def nc07(c):
        c["side_frame"]["slots"][-1]["expr"] = ["iter", 9]

    def nc08(c):
        c["cut"]["gaps"][-1] = 10
        recompute_cut_metadata(c)

    def nc09(c):
        c["cut"]["p0"] = 8
        recompute_cut_metadata(c)

    def nc10(c):
        # Violate 767*b <= 256*a while keeping p0=9, 1<=g<=9, valid metadata!
        # Wait: any p0=9 has 3-z < 2^-8 so z > 767/256; test bad cut_floor metadata / below 767/256 check
        c["meta"]["cut_floor_num"] = 191
        c["meta"]["cut_floor_den"] = 64

    def nc11(c):
        # Drop deg 9 & 10 slots (revert to D<=8 saturation: 40 Double + 28 Side) on our bit-17/19 cut -> score > 0!
        c["double_frame"]["slots"] = [sl for sl in c["double_frame"]["slots"] if sl["deg"] <= 8]
        old_s = c["side_frame"]["slots"]
        keep_idx = [i for i, sl in enumerate(old_s) if sl["deg"] <= 8]
        remap = {old: new for new, old in enumerate(keep_idx)}
        new_s = []
        for old in keep_idx:
            sl = copy.deepcopy(old_s[old])
            if sl["expr"][0] == "sq":
                sl["expr"] = ["sq", remap[sl["expr"][1]]]
            elif sl["expr"][0] == "br":
                sl["expr"] = ["br", remap[sl["expr"][1]], remap[sl["expr"][2]]]
            new_s.append(sl)
        c["side_frame"]["slots"] = new_s
        c["side_frame"]["counts"] = [sum(1 for sl in new_s if sl["min_v"] <= v) for v in range(9)]

    def nc12(c):
        # Tighten to forbidden bit 16 ([3, 1, 3, 9]) with valid metadata -> score > 0!
        c["cut"]["gaps"] = [3, 1, 3, 9]
        recompute_cut_metadata(c)

    def nc13(c):
        c["cut"]["bound_num"] += 1

    def nc14(c):
        c["meta"]["d10_templates_sha256"] = "0" * 64

    def nc15(c):
        # Append word [0]*10 (contains 0^4 from words0, fails cancel on (s=0, j=0)!)
        c["double_frame"]["slots"][-1]["probe"].append([0] * 10)

    return [
        ("NC01_double_deg10_probe_corrupt", ("cancel", "pairing"), nc01),
        ("NC02_double_non_ideal_gen", ("generator",), nc02),
        ("NC03_double_duplicate_slot", ("pairing",), nc03),
        ("NC04_double_deg9_probe_corrupt", ("cancel", "pairing"), nc04),
        ("NC05_side_deg10_probe_corrupt", ("cancel", "pairing"), nc05),
        ("NC06_side_premature_min_v", ("premature", "min_v", "placement"), nc06),
        ("NC07_side_iter_m9", ("iter",), nc07),
        ("NC08_gap_exceeds_9", ("gap", "p <= 9"), nc08),
        ("NC09_p0_below_9", ("p0",), nc09),
        ("NC10_downgraded_cut_floor_191_64", ("767/256", "cut_floor"), nc10),
        ("NC11_revert_to_d8_frames_score_pos", ("score",), nc11),
        ("NC12_forbidden_bit16_score_pos", ("score",), nc12),
        ("NC13_tampered_bound_num", ("bound",), nc13),
        ("NC14_tampered_d10_template_sha256", ("sha256", "sha-256"), nc14),
        ("NC15_cancel_gate_0pow10_probe", ("cancel",), nc15),
    ]


def main() -> None:
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c33a_col2026.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        raw_text = fh.read()
    cert = json.loads(raw_text, parse_float=v1.v1_reject_float)

    v1_pre = v1.v1_derive_templates(10)
    v2_pre = v2.v2_build_templates_bottom_up(10)

    r1 = v1.v1_verify_dict(cert, precomputed_templates=v1_pre)
    r2 = v2.v2_run_certificate(cert, cached_templates=v2_pre)
    if (r1["bound"].numerator, r1["bound"].denominator) != r2["bound"]:
        raise RuntimeError("V1 and V2 positive control bounds disagree!")
    if (r1["score"].numerator, r1["score"].denominator) != r2["score"]:
        raise RuntimeError("V1 and V2 positive control scores disagree!")
    print(f"[PASS POS] V1 and V2 agree identically: A(2) >= {r2['bound'][0]} / {r2['bound'][1]}")

    # NC00: JSON float rejection
    bad_json = raw_text.replace('"p0":9', '"p0":9.0')
    for tag, fn in (("V1", v1.v1_reject_float), ("V2", v2.v2_forbid_float)):
        try:
            json.loads(bad_json, parse_float=fn)
            raise RuntimeError(f"{tag} FAILED to reject NC00 JSON float!")
        except (v1.V1CheckError, v2.V2VerificationFailure):
            pass
    print("  [PASS NC] NC00_json_float_literal: rejected by V1 and V2")

    controls = build_controls()
    for name, keywords, mutator in controls:
        mut1 = copy.deepcopy(cert)
        mutator(mut1)
        try:
            v1.v1_verify_dict(mut1, precomputed_templates=v1_pre)
            raise RuntimeError(f"V1 FAILED to reject {name}")
        except v1.V1CheckError as err1:
            msg1 = str(err1)

        mut2 = copy.deepcopy(cert)
        mutator(mut2)
        try:
            v2.v2_run_certificate(mut2, cached_templates=v2_pre)
            raise RuntimeError(f"V2 FAILED to reject {name}")
        except v2.V2VerificationFailure as err2:
            msg2 = str(err2)

        if not any(kw in msg1.lower() for kw in keywords):
            raise RuntimeError(f"V1 rejected {name} on unexpected branch: {msg1!r} (expected one of {keywords})")
        if not any(kw in msg2.lower() for kw in keywords):
            raise RuntimeError(f"V2 rejected {name} on unexpected branch: {msg2!r} (expected one of {keywords})")

        print(f"  [PASS NC] {name}\n            V1: {msg1}\n            V2: {msg2}")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"[ALL PASS] {len(controls) + 1}/{len(controls) + 1} hostile negative controls (NC00..NC15) rejected on exact branches by BOTH V1 and V2 in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
