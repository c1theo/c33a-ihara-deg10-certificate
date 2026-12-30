#!/usr/bin/env python3
"""
Standalone zero-float, zero-true-division, zero-assert Python 3 stdlib Verifier V1
for Constant 33a (Binary Ihara Constant A(2) lower bound, [Col2026-33a]).

Certifies:
    A(2) >= 720575940379279350 / 2016437848047353773 = 0.357350930045802946...

Algorithmic architecture (V1):
  1. Re-derives all 7 exact degree-10 reversed Taylor templates words0..words6 from
     first principles via the recursive paired-convolution recurrence of
     spiderduckpig/binary-ihara (UnitDistance/Ihara/Nine/Identities/Accuracy.lean)
     using bit-carry split DFS; cross-checks the degree<=8 projection against the
     pinned SHA-256 of Eight/Raw/Data.lean and the full D=10 templates SHA-256.
  2. Evaluates all 86 Double PBW slots (ideal(z_0) + ideal(z_1), deg <= 10) and all
     51 Side PBW slots (sideWith(8, v) + ideal(z_1), m <= min(v, 8), deg <= 10) as
     F_2 polynomial sets of word tuples, checks Eight/Coordinate/Test.lean cancel on
     all 49 cyclic translates folded(s, j), and verifies exact 86x86 and 51x51
     identity pairing matrices over F_2.
  3. Verifies the period-56 binary cut (p0=9, max(gaps)=9, 767*b <= 256*a) across
     two complete periods (injectivity, rawOrder, anchor/companion distance windows,
     coin weights, weight_shift, coin_shift, distance_shift, and affine growth).
  4. Evaluates 1 - 3*t + 7*R < 0 and A(2) >= 10 / (7*(1 + z)) using exact Fraction
     arithmetic with zero float literals, zero ast.Div operators, and zero asserts.
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import time


EXPECTED_D8_SHA256 = "09c60e93b20916a7a07e6a73975fc2b5ed28c03b0b0d2037a3777d8d3dc41567"
EXPECTED_D8_LENS = (302, 316, 182, 92, 32)
EXPECTED_D10_LENS = (4630, 5092, 3185, 1856, 968, 432, 128)


class V1CheckError(ValueError):
    """Raised when any mathematical or structural check fails in Verifier V1."""


def v1_reject_float(raw: str) -> None:
    raise V1CheckError(f"JSON float literal forbidden: {raw}")


def v1_require(cond: bool, msg: str) -> None:
    if not cond:
        raise V1CheckError(msg)


def v1_frac_div(num_f: Fraction, den_f: Fraction) -> Fraction:
    v1_require(den_f != 0, "division by zero in exact Fraction quotient")
    return Fraction(num_f.numerator * den_f.denominator, num_f.denominator * den_f.numerator)


def v1_format_dec(val: Fraction, digits: int = 18) -> str:
    sign = "-" if val < 0 else ""
    mag = -val if val < 0 else val
    scale = 10 ** digits
    scaled = (mag.numerator * scale) // mag.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def v1_low_bit(b: int) -> int:
    return b & -b


def v1_popcount(n: int) -> int:
    v1_require(isinstance(n, int) and not isinstance(n, bool) and n >= 0, "popcount requires nonneg int")
    return n.bit_count()


def v1_high_weight(j: int, m: int) -> int:
    return (m >> j) + v1_popcount(m & ((1 << j) - 1))


def v1_lucas_bit(a: int, b: int) -> bool:
    return (a & b) == a


def v1_mul_trunc(p: frozenset, q: frozenset, max_len: int) -> frozenset:
    if not p or not q:
        return frozenset()
    out: set[tuple[int, ...]] = set()
    for w1 in p:
        rem = max_len - len(w1)
        if rem < 0:
            continue
        for w2 in q:
            if len(w2) <= rem:
                w = w1 + w2
                if w in out:
                    out.remove(w)
                else:
                    out.add(w)
    return frozenset(out)


def v1_bit_splits(b: int, max_n: int) -> list[int]:
    bit_len = b.bit_length()
    out: list[int] = []

    def walk(k: int, carry: int, rem: int, cur_i: int) -> None:
        b_rem = (b >> k) - carry
        if b_rem < 0:
            return
        if b_rem == 0:
            if 0 < cur_i < b:
                out.append(cur_i)
            return
        if b_rem.bit_count() > rem or k >= bit_len:
            return
        bk = (b >> k) & 1
        for xi in (0, 1):
            for xj in (0, 1):
                s = xi + xj + carry
                if (s & 1) == bk and xi + xj <= rem:
                    walk(k + 1, s >> 1, rem - xi - xj, cur_i | (xi << k))

    walk(0, 0, max_n, 0)
    return out


@lru_cache(maxsize=None)
def v1_target_poly(a: int, b: int, max_len: int) -> frozenset:
    if v1_popcount(b) > max_len:
        return frozenset()
    if a == 0 and b == v1_low_bit(b):
        return frozenset({(b.bit_length() - 1,)})
    acc: set[tuple[int, ...]] = set()
    if a <= 1:
        if b == v1_low_bit(b):
            acc.add((b.bit_length() - 1,))
    else:
        if v1_lucas_bit(a, b):
            acc ^= set(v1_target_poly(0, b, max_len))
    lb = v1_low_bit(b)
    for i in v1_bit_splits(b, max_len):
        if a == 0:
            use = v1_lucas_bit(lb, i)
        elif a == 1:
            use = not v1_lucas_bit(lb, i)
        else:
            use = v1_lucas_bit(a, i)
        if not use:
            continue
        oi = v1_popcount(i)
        oj = v1_popcount(b - i)
        left_p = v1_target_poly(0, i, max_len - oj)
        if not left_p:
            continue
        right_p = v1_target_poly(1, b - i, max_len - oi)
        if not right_p:
            continue
        acc ^= v1_mul_trunc(left_p, right_p, max_len)
    return frozenset(acc)


def v1_derive_templates(deg_max: int) -> tuple[list[list[tuple[int, ...]]], dict[tuple[int, int], set[tuple[int, ...]]]]:
    v1_require(deg_max == 10, f"Expected degree 10, got {deg_max}")
    num_templates = deg_max - 3
    raw: list[list[tuple[int, ...]]] = []
    for j in range(num_templates):
        a = 1 << (deg_max + j)
        b = (1 << deg_max) * (3 * (1 << j) + 1)
        v1_require(b < (1 << 32), f"b={b} exceeds 2^32 bound of Nine/Identities/Accuracy.lean")
        poly = v1_target_poly(a, b, deg_max)
        top = deg_max + j
        words: list[tuple[int, ...]] = []
        for w in poly:
            v1_require(j + 4 <= len(w) <= deg_max, f"Template j={j} word len {len(w)} out of [{j+4}, {deg_max}]")
            for c in w:
                v1_require(0 <= c <= top, f"Template j={j} letter {c} exceeds {top}")
            words.append(tuple(top - c for c in reversed(w)))
        words.sort()
        v1_require(len(words) == EXPECTED_D10_LENS[j], f"Template j={j} count {len(words)} != {EXPECTED_D10_LENS[j]}")
        raw.append(words)

    d8_proj = [sorted([list(w) for w in raw[j] if len(w) <= 8]) for j in range(5)]
    for j in range(5):
        v1_require(len(d8_proj[j]) == EXPECTED_D8_LENS[j], f"D<=8 projection j={j} mismatch")
    d8_hash = hashlib.sha256(json.dumps(d8_proj, separators=(",", ":")).encode("utf-8")).hexdigest()
    v1_require(d8_hash == EXPECTED_D8_SHA256, f"D<=8 Eight/Raw/Data.lean SHA-256 mismatch: {d8_hash}")

    folded: dict[tuple[int, int], set[tuple[int, ...]]] = {}
    for s in range(7):
        for j in range(num_templates):
            st: set[tuple[int, ...]] = set()
            for w in raw[j]:
                tw = tuple((s + c) % 7 for c in w)
                if tw in st:
                    st.remove(tw)
                else:
                    st.add(tw)
            folded[(s, j)] = st
    return raw, folded


def v1_set_mul(p: set[tuple[int, ...]], q: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    out: set[tuple[int, ...]] = set()
    for w1 in p:
        for w2 in q:
            w = w1 + w2
            if w in out:
                out.remove(w)
            else:
                out.add(w)
    return out


def v1_set_sq(p: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    return v1_set_mul(p, p)


def v1_set_br(p: set[tuple[int, ...]], q: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    return v1_set_mul(p, q) ^ v1_set_mul(q, p)


def v1_iter_poly(m: int) -> set[tuple[int, ...]]:
    v1_require(isinstance(m, int) and not isinstance(m, bool) and 0 <= m <= 8, f"iter m={m} out of [0, 8]")
    cur = v1_set_sq({((-m) % 7,)})
    for k in range(m - 1, -1, -1):
        cur = v1_set_br({((-k) % 7,)}, cur)
    return cur


def v1_cancel_probe(
    probe: list[tuple[int, ...]],
    deg: int,
    folded: dict[tuple[int, int], set[tuple[int, ...]]],
    num_templates: int,
) -> bool:
    if not probe or len(probe) != len(set(probe)):
        return False
    if not (1 <= deg <= 10):
        return False
    for w in probe:
        if len(w) != deg:
            return False
        for c in w:
            if not (isinstance(c, int) and not isinstance(c, bool) and 0 <= c < 7):
                return False
    if deg < 4:
        return True
    for s in range(7):
        for j in range(num_templates):
            fset = folded[(s, j)]
            seen: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
            for w in probe:
                for i in range(deg + 1 - 4):
                    pref = w[:i]
                    for k in range(deg - i + 1 - 4):
                        suf = w[deg - k:]
                        key = (pref, suf)
                        if key in seen:
                            continue
                        seen.add(key)
                        cnt = 0
                        for w2 in probe:
                            if w2[:i] == pref and w2[deg - k:] == suf and w2[i:deg - k] in fset:
                                cnt += 1
                        if (cnt & 1) != 0:
                            return False
    return True


def v1_check_double(
    frame: dict,
    folded: dict[tuple[int, int], set[tuple[int, ...]]],
    num_templates: int,
) -> tuple[int, ...]:
    slots = frame["slots"]
    v1_require(isinstance(slots, list) and len(slots) > 0, "Empty double frame")
    polys: list[set[tuple[int, ...]]] = []
    degs: list[int] = []
    probes: list[list[tuple[int, ...]]] = []

    for idx, sl in enumerate(slots):
        deg = sl["deg"]
        expr = sl["expr"]
        v1_require(isinstance(deg, int) and not isinstance(deg, bool), f"Double slot {idx} bad deg")
        v1_require(isinstance(expr, list) and len(expr) >= 2, f"Double slot {idx} bad expr")
        op = expr[0]
        if op == "gen":
            v1_require(len(expr) == 2 and expr[1] in (0, 1), f"Double slot {idx} illegal generator {expr}")
            poly = {(expr[1],)}
            exp_deg = 1
        elif op == "sq":
            v1_require(len(expr) == 2 and isinstance(expr[1], int) and not isinstance(expr[1], bool), "bad sq")
            ref = expr[1]
            v1_require(0 <= ref < idx, f"Double slot {idx} sq ref {ref} out of range")
            poly = v1_set_sq(polys[ref])
            exp_deg = 2 * degs[ref]
        elif op == "br":
            v1_require(len(expr) == 3, "bad br len")
            r1, r2 = expr[1], expr[2]
            v1_require(
                isinstance(r1, int) and not isinstance(r1, bool) and
                isinstance(r2, int) and not isinstance(r2, bool) and
                0 <= r1 < idx and 0 <= r2 < idx,
                f"Double slot {idx} br refs {r1},{r2} out of range",
            )
            poly = v1_set_br(polys[r1], polys[r2])
            exp_deg = degs[r1] + degs[r2]
        else:
            raise V1CheckError(f"Unknown Double op {op}")

        v1_require(deg == exp_deg and 1 <= deg <= 10, f"Double slot {idx} degree mismatch {deg} vs {exp_deg}")
        v1_require(bool(poly) and all(len(w) == deg for w in poly), f"Double slot {idx} non-homogeneous or zero")
        pr = [tuple(w) for w in sl["probe"]]
        v1_require(v1_cancel_probe(pr, deg, folded, num_templates), f"Double probe {idx} failed cancel")
        polys.append(poly)
        degs.append(deg)
        probes.append(pr)

    n_slots = len(slots)
    for i in range(n_slots):
        pr_i = probes[i]
        for k in range(n_slots):
            val = sum(1 for w in pr_i if w in polys[k]) & 1
            exp = 1 if i == k else 0
            v1_require(val == exp, f"Double pairing mismatch at ({i}, {k}): got {val}, exp {exp}")
    return tuple(degs)


def v1_check_side(
    frame: dict,
    folded: dict[tuple[int, int], set[tuple[int, ...]]],
    num_templates: int,
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    max_m = frame["max_m"]
    v1_require(isinstance(max_m, int) and not isinstance(max_m, bool) and max_m == 8, f"Expected max_m=8, got {max_m}")
    counts = tuple(frame["counts"])
    slots = frame["slots"]
    n_slots = len(slots)
    v1_require(len(counts) == max_m + 1 and counts[-1] == n_slots, "Invalid Side counts length or total")
    for v in range(max_m):
        v1_require(0 < counts[v] <= counts[v + 1], "Non-monotonic Side counts")

    polys: list[set[tuple[int, ...]]] = []
    degs: list[int] = []
    min_vs: list[int] = []
    probes: list[list[tuple[int, ...]]] = []

    for idx, sl in enumerate(slots):
        deg = sl["deg"]
        min_v = sl["min_v"]
        expr = sl["expr"]
        v1_require(isinstance(deg, int) and not isinstance(deg, bool), f"Side slot {idx} bad deg")
        v1_require(isinstance(min_v, int) and not isinstance(min_v, bool) and 0 <= min_v <= max_m, f"Side slot {idx} bad min_v")
        v1_require(isinstance(expr, list) and len(expr) >= 1, f"Side slot {idx} bad expr")
        op = expr[0]
        if op == "b":
            v1_require(len(expr) == 1, "bad b expr")
            poly = {(1,)}
            exp_deg = 1
            req_v = 0
        elif op == "iter":
            v1_require(len(expr) == 2 and isinstance(expr[1], int) and not isinstance(expr[1], bool), "bad iter expr")
            m = expr[1]
            v1_require(0 <= m <= max_m, f"Side slot {idx} iter m={m} out of [0, {max_m}]")
            poly = v1_iter_poly(m)
            exp_deg = m + 2
            req_v = m
        elif op == "sq":
            v1_require(len(expr) == 2 and isinstance(expr[1], int) and not isinstance(expr[1], bool), "bad sq expr")
            ref = expr[1]
            v1_require(0 <= ref < idx, f"Side slot {idx} sq ref {ref} out of range")
            poly = v1_set_sq(polys[ref])
            exp_deg = 2 * degs[ref]
            req_v = min_vs[ref]
        elif op == "br":
            v1_require(len(expr) == 3, "bad br expr")
            r1, r2 = expr[1], expr[2]
            v1_require(
                isinstance(r1, int) and not isinstance(r1, bool) and
                isinstance(r2, int) and not isinstance(r2, bool) and
                0 <= r1 < idx and 0 <= r2 < idx,
                f"Side slot {idx} br refs {r1},{r2} out of range",
            )
            poly = v1_set_br(polys[r1], polys[r2])
            exp_deg = degs[r1] + degs[r2]
            req_v = max(min_vs[r1], min_vs[r2])
        else:
            raise V1CheckError(f"Unknown Side op {op}")

        v1_require(deg == exp_deg and 1 <= deg <= 10, f"Side slot {idx} deg mismatch {deg} vs {exp_deg}")
        v1_require(min_v >= req_v, f"Side slot {idx} min_v={min_v} < req_v={req_v}")
        v1_require(idx < counts[min_v], f"Side slot {idx} outside counts[{min_v}]={counts[min_v]}")
        for v in range(min_v):
            v1_require(idx >= counts[v], f"Side slot {idx} (min_v={min_v}) included prematurely at v={v}")
        v1_require(bool(poly) and all(len(w) == deg for w in poly), f"Side slot {idx} zero or non-homogeneous")
        pr = [tuple(w) for w in sl["probe"]]
        v1_require(v1_cancel_probe(pr, deg, folded, num_templates), f"Side probe {idx} failed cancel")
        polys.append(poly)
        degs.append(deg)
        min_vs.append(min_v)
        probes.append(pr)

    for i in range(n_slots):
        pr_i = probes[i]
        for k in range(n_slots):
            val = sum(1 for w in pr_i if w in polys[k]) & 1
            exp = 1 if i == k else 0
            v1_require(val == exp, f"Side pairing mismatch at ({i}, {k}): got {val}, exp {exp}")
    return tuple(degs), counts


def v1_eval_prices(
    t: Fraction,
    p0: int,
    gaps: tuple[int, ...],
    shift_per: int,
    double_degs: tuple[int, ...],
    side_degs: tuple[int, ...],
    side_counts: tuple[int, ...],
) -> dict:
    v1_require(Fraction(0) < t < Fraction(1), "t must satisfy 0 < t < 1")
    one = Fraction(1)
    h_val = (one + t) * (one + t * t)
    a_val = one
    for d in double_degs:
        a_val *= one + (t ** d)

    max_k = max(p0, max(gaps))
    h_list: list[Fraction] = []
    for v in range(max_k + 1):
        cnt = side_counts[min(v, len(side_counts) - 1)]
        prod = one
        for i in range(cnt):
            prod *= one + (t ** side_degs[i])
        h_list.append(prod)

    u_list: list[Fraction] = [t * (v1_frac_div(one - t, a_val) + v1_frac_div(t, h_val))]
    pref = Fraction(0)
    for k in range(max_k):
        u_list.append(v1_frac_div(one, h_val) + pref + v1_frac_div(t ** (2 * k + 3), h_list[k]))
        pref += v1_frac_div(t ** (2 * k + 2), h_list[k])

    cstar = one - v1_frac_div((one - t) * (t ** 3), h_val)
    v1_require(cstar > 0 and all(u > 0 for u in u_list), "cstar and u_k must be positive")

    v_map: dict[int, Fraction] = {}
    for g in set(gaps):
        v_map[g] = cstar + sum((t ** (aa + 2)) * u_list[g - 1 - aa] for aa in range(g))

    init_price = sum((t ** (j + 4)) * u_list[p0 - j] for j in range(p0 + 1))

    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    period_price = sum((t ** d_list[idx]) * v_map[gaps[idx]] for idx in range(len(gaps)))

    direct_period = Fraction(0)
    for idx, g in enumerate(gaps):
        d_b = d_list[idx]
        direct_period += (t ** d_b) * cstar
        for a_off in range(1, g + 1):
            direct_period += (t ** (d_b + a_off + 1)) * u_list[g - a_off]
    v1_require(direct_period == period_price, "Direct Code.price period sum mismatch")

    denom = one - (t ** shift_per)
    v1_require(denom > 0, "1 - t^shift_per must be positive")

    r_val = init_price + v1_frac_div(period_price, denom)
    score = one - Fraction(3) * t + Fraction(7) * r_val
    return {"A": a_val, "R": r_val, "score": score}


def v1_check_cut(
    cut: dict,
    double_degs: tuple[int, ...],
    side_degs: tuple[int, ...],
    side_counts: tuple[int, ...],
) -> dict:
    for fld in ("t_num", "t_den", "p0", "period", "occupied_per_period", "weight_shift", "cut_a", "cut_b", "bound_num", "bound_den"):
        val = cut[fld]
        v1_require(isinstance(val, int) and not isinstance(val, bool), f"Cut field {fld} not int")
    v1_require(cut["t_den"] > 0 and cut["cut_b"] > 0 and cut["bound_den"] > 0, "Non-positive denominator in cut")
    t = Fraction(cut["t_num"], cut["t_den"])
    p0 = cut["p0"]
    gaps = tuple(cut["gaps"])
    v1_require(p0 == 9, f"Expected p0 == 9, got {p0}")
    v1_require(len(gaps) > 0 and all(isinstance(g, int) and not isinstance(g, bool) and 1 <= g <= 9 for g in gaps),
               "All gaps must satisfy 1 <= g <= 9 (matching hp : p <= 9)")

    period = sum(gaps)
    r_bits = len(gaps)
    shift_per = period - r_bits
    v1_require(period == cut["period"] and r_bits == cut["occupied_per_period"] and shift_per == cut["weight_shift"],
               "Cut period/occupied/weight_shift metadata mismatch")
    v1_require(shift_per > 0, "weight_shift must be positive")

    pos = [p0]
    for g in gaps[:-1]:
        pos.append(pos[-1] + g)
    v1_require(pos[-1] + gaps[-1] == p0 + period and pos[-1] <= period, "Occupied bit positions inconsistent with period")

    b_unred = (1 << period) - 1
    num_3mz = sum(1 << (period - p) for p in pos)
    a_unred = 3 * b_unred - num_3mz

    v1_require(2 * b_unred < a_unred < 3 * b_unred, "Cut must satisfy 2 < a/b < 3")
    v1_require(767 * b_unred <= 256 * a_unred, "Cut violates 767*b <= 256*a (required for D=10 High.weight >= 11)")
    v1_require(v1_popcount(b_unred - num_3mz) == shift_per, "popcount(b - num_3mz) != shift_per")

    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    offsets = [p - p0 for p in pos]

    def classify(jj: int, m: int):
        if jj < p0 + 1 and 3 * (1 << jj) < m:
            return ("inl", jj), False, jj + 4, p0 - jj, 4, jj
        s = 1 if a_unred * (1 << jj) < b_unred * (m - 1) else 0
        i_val = jj - (p0 + s)
        v1_require(i_val >= 0, f"Negative periodic index at ({jj}, {m})")
        n_per, rem = divmod(i_val, period)
        idx = 0
        for k in range(r_bits):
            if offsets[k] <= rem:
                idx = k
        a_off = rem + p0 + s - pos[idx]
        v1_require(0 <= a_off <= gaps[idx], f"Invalid a_off={a_off} at ({jj}, {m})")
        is_anchor = (a_off == 0)
        shift = shift_per * n_per + d_list[idx] + (0 if is_anchor else a_off + 1)
        p_val = gaps[idx] - a_off
        raw_order = shift_per * n_per + d_list[idx] + (0 if is_anchor else 1)
        level = period * n_per + pos[idx] + a_off
        return ("inr", n_per, idx, a_off), is_anchor, shift, p_val, raw_order, level

    base_end = p0 + 1 + period
    second_end = p0 + 1 + 2 * period
    entries: list[tuple[int, int]] = []
    for jj in range(second_end):
        if jj == 0:
            entries.append((0, 4))
        else:
            lo = (a_unred * (1 << jj)) // b_unred + 1
            hi = (a_unred * ((1 << jj) + 1)) // b_unred
            for m in range(lo, hi + 1):
                if (m & 1) == 1:
                    entries.append((jj, m))

    entry_set = set(entries)
    used_codes = set()
    max_growth_const = 0
    for jj, m in entries:
        code, is_anchor, shift, p_val, raw_order, level = classify(jj, m)
        v1_require(code not in used_codes, f"Duplicate code {code} at ({jj}, {m})")
        used_codes.add(code)
        hw = v1_high_weight(jj, m)
        v1_require(level == jj and raw_order == hw, f"Level/rawOrder mismatch at ({jj}, {m})")
        v1_require((not is_anchor) == (a_unred * (1 << jj) < b_unred * (m - 1)), f"Anchor predicate mismatch at ({jj}, {m})")
        if jj < base_end:
            diff_g = shift_per * jj - period * hw
            if diff_g > max_growth_const:
                max_growth_const = diff_g
        if is_anchor:
            v1_require(jj > 0 and (m & 1) == 1 and m < 3 * (1 << jj) and hw == shift and shift >= 11,
                       f"Anchor invariant failed at ({jj}, {m})")
        else:
            diff = b_unred * (m - 1) - a_unred * (1 << jj)
            v1_require(m > 3 and 0 <= p_val <= 9 and diff > 0, f"Companion bounds failed at ({jj}, {m})")
            v1_require(b_unred < diff * (1 << p_val) < 2 * b_unred, f"Companion distance window failed at ({jj}, {m})")
            v1_require(v1_high_weight(jj, m - 3) + 3 == shift, f"Companion coin weight mismatch at ({jj}, {m})")
        if jj >= p0 + 1:
            v1_require(2 * (1 << jj) <= m - 3 and m < 3 * (1 << jj), f"Late condition failed at ({jj}, {m})")
        if p0 + 1 <= jj < base_end:
            jj2 = jj + period
            m2 = m + (1 << jj) * a_unred
            v1_require((jj2, m2) in entry_set, f"Periodic image ({jj2}, {m2}) missing for ({jj}, {m})")
            v1_require(v1_high_weight(jj2, m2) == hw + shift_per, f"weight_shift failed at ({jj}, {m})")
            v1_require(v1_high_weight(jj2, m2 - 3) == v1_high_weight(jj, m - 3) + shift_per, f"coin_shift failed at ({jj}, {m})")
            v1_require(b_unred * (m2 - 1) - a_unred * (1 << jj2) == b_unred * (m - 1) - a_unred * (1 << jj),
                       f"distance_shift failed at ({jj}, {m})")
        # Direct D=10 label classification check: every non-Three.num entry has High.weight >= 11
        three_num = 4 if jj == 0 else (3 * (1 << jj) + 1)
        if m != three_num:
            v1_require(hw >= 11, f"Non-Three.num entry ({jj}, {m}) has High.weight={hw} < 11")

    prices = v1_eval_prices(t, p0, gaps, shift_per, double_degs, side_degs, side_counts)
    v1_require(prices["score"] < 0, f"Score not strictly negative: {v1_format_dec(prices['score'], 20)}")

    z_frac = Fraction(a_unred, b_unred)
    bound = v1_frac_div(Fraction(10, 7), Fraction(1) + z_frac)
    v1_require(z_frac == Fraction(cut["cut_a"], cut["cut_b"]), "cut_a/cut_b mismatch")
    v1_require(bound == Fraction(cut["bound_num"], cut["bound_den"]), "bound_num/bound_den mismatch")
    return {
        "z": z_frac,
        "bound": bound,
        "score": prices["score"],
        "R": prices["R"],
        "entries_checked": len(entries),
        "growth_const": max_growth_const,
    }


def v1_verify_dict(cert: dict, precomputed_templates=None) -> dict:
    meta = cert["meta"]
    deg_max = meta["degree"]
    v1_require(isinstance(deg_max, int) and not isinstance(deg_max, bool) and deg_max == 10, "meta.degree must be 10")
    v1_require(meta["cut_floor_num"] == 767 and meta["cut_floor_den"] == 256, "meta cut_floor must be 767/256")
    if precomputed_templates is None:
        raw, folded = v1_derive_templates(deg_max)
    else:
        raw, folded = precomputed_templates
    d10_hash = hashlib.sha256(json.dumps([[list(w) for w in ws] for ws in raw], separators=(",", ":")).encode("utf-8")).hexdigest()
    v1_require(meta["d8_templates_sha256"] == EXPECTED_D8_SHA256, "meta d8_templates_sha256 mismatch")
    v1_require(meta["d10_templates_sha256"] == d10_hash, "meta d10_templates_sha256 mismatch")

    num_templates = deg_max - 3
    double_degs = v1_check_double(cert["double_frame"], folded, num_templates)
    side_degs, side_counts = v1_check_side(cert["side_frame"], folded, num_templates)
    res = v1_check_cut(cert["cut"], double_degs, side_degs, side_counts)
    res["double_slots"] = len(double_degs)
    res["side_slots"] = len(side_degs)
    return res


def main() -> None:
    t0 = time.monotonic()
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.joinpath("cert_c33a_col2026.json")
    raw_text = cert_path.read_text(encoding="utf-8")
    cert = json.loads(raw_text, parse_float=v1_reject_float)
    res = v1_verify_dict(cert)

    sdp = Fraction(16382, 45843)
    tir_v2 = Fraction(8578285004515230, 24005244262097521)
    v1_require(res["bound"] > tir_v2 > sdp, "Certified bound does not strictly beat Tir2026-33a-v2 and SDP2026-33a")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"[V1 PASS] Derived 7 D=10 templates from Nine/Identities recurrence (D<=8 SHA-256 matches Lean Eight/Raw/Data.lean)")
    print(f"[V1 PASS] Double PBW frame: {res['double_slots']} slots through deg 10, 49-translate cancel + 86x86 F_2 identity")
    print(f"[V1 PASS] Side PBW frame:   {res['side_slots']} slots through deg 10 (m<=8), 49-translate cancel + 51x51 F_2 identity")
    print(f"[V1 PASS] Cut verification: {res['entries_checked']} entries across 2 periods, growth C={res['growth_const']}, z={res['z']}")
    print(f"[V1 PASS] Exact score:      1 - 3t + 7R = {v1_format_dec(res['score'], 20)} < 0")
    print(f"[V1 PASS] Exact A(2) LB:    {res['bound'].numerator} / {res['bound'].denominator} = {v1_format_dec(res['bound'], 20)}")
    print(f"          Gain vs Tir v2:   +{v1_format_dec(res['bound'] - tir_v2, 16)}")
    print(f"          Gain vs SDP:      +{v1_format_dec(res['bound'] - sdp, 16)}")
    print(f"[V1 PASS] Completed in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
