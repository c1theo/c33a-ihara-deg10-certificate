#!/usr/bin/env python3
"""
Standalone zero-float, zero-fractions, zero-true-division, zero-assert Python 3 stdlib
Verifier V2 for Constant 33a (Binary Ihara Constant A(2) lower bound, [Col2026-33a]).

Algorithmically orthogonal to verify_c33a_v1.py (zero shared non-main helper names):
  1. Re-derives all 7 exact degree-10 Taylor templates bottom-up using integer-packed
     words (5-bit letter slots) and formal power series inversion P(x) * P(x)^(-1) = 1
     with sorted-list symmetric-difference merging (zero sets, zero recursive memo).
  2. Encodes every 7-letter word of length d as an exact integer (d, base7_code),
     represents F_2 polynomials as sorted deduplicated integer lists merged in linear
     time, and checks Eight/Coordinate/Test.lean cancel by context-bucketing probe
     words before checking parity against pre-indexed folded translate tables.
  3. Verifies the periodic binary cut and exact rational inequality 1 - 3*t + 7*R < 0
     using pure Python integer pairs (num, den) with explicit Euclidean GCD reduction
     and exact integer cross-multiplication (does not import `fractions` or `math`).
"""

import hashlib
import json
from pathlib import Path
import sys
import time


PINNED_LEAN_D8_DIGEST = "09c60e93b20916a7a07e6a73975fc2b5ed28c03b0b0d2037a3777d8d3dc41567"
POW7 = tuple(7 ** k for k in range(12))


class V2VerificationFailure(RuntimeError):
    """Raised on any verification failure in Verifier V2."""


def v2_fail(msg: str) -> None:
    raise V2VerificationFailure(msg)


def v2_forbid_float(token: str) -> None:
    v2_fail(f"Forbidden JSON float scalar: {token}")


def v2_is_int(x) -> bool:
    return type(x) is int


def v2_gcd(a: int, b: int) -> int:
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def v2_rat_norm(n: int, d: int) -> tuple[int, int]:
    if d == 0:
        v2_fail("Zero denominator in pure-integer rational arithmetic")
    if d < 0:
        n = -n
        d = -d
    if n == 0:
        return (0, 1)
    g = v2_gcd(n, d)
    return (n // g, d // g)


def v2_rat_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return v2_rat_norm(x[0] * y[1] + y[0] * x[1], x[1] * y[1])


def v2_rat_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return v2_rat_norm(x[0] * y[1] - y[0] * x[1], x[1] * y[1])


def v2_rat_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return v2_rat_norm(x[0] * y[0], x[1] * y[1])


def v2_rat_inv(x: tuple[int, int]) -> tuple[int, int]:
    if x[0] == 0:
        v2_fail("Inverse of zero rational")
    return v2_rat_norm(x[1], x[0])


def v2_rat_pow(x: tuple[int, int], exp: int) -> tuple[int, int]:
    if exp < 0:
        v2_fail("Negative exponent in v2_rat_pow")
    return (x[0] ** exp, x[1] ** exp)


def v2_rat_str(x: tuple[int, int], places: int = 20) -> str:
    n, d = x
    sign = "-" if n < 0 else ""
    mag = -n if n < 0 else n
    scale = 10 ** places
    q = (mag * scale) // d
    ip, dp = divmod(q, scale)
    return f"{sign}{ip}.{dp:0{places}d}"


def v2_xor_merge(xs: list[int], ys: list[int]) -> list[int]:
    """Symmetric difference of two strictly ascending integer lists in O(|xs| + |ys|)."""
    out: list[int] = []
    i = 0
    j = 0
    nx = len(xs)
    ny = len(ys)
    while i < nx and j < ny:
        a = xs[i]
        b = ys[j]
        if a < b:
            out.append(a)
            i += 1
        elif b < a:
            out.append(b)
            j += 1
        else:
            i += 1
            j += 1
    if i < nx:
        out.extend(xs[i:])
    if j < ny:
        out.extend(ys[j:])
    return out


def v2_dedup_xor(items: list[int]) -> list[int]:
    """Sort and cancel duplicate pairs modulo 2."""
    if not items:
        return []
    items.sort()
    out: list[int] = []
    i = 0
    n = len(items)
    while i < n:
        val = items[i]
        j = i + 1
        while j < n and items[j] == val:
            j += 1
        if ((j - i) & 1) == 1:
            out.append(val)
        i = j
    return out


# Packed word format for template generation: (len << 60) | packed_5bit_letters
# Supports words of length <= 10 with letters in [0, 31].
def v2_pack_concat(u: int, v: int) -> int:
    lu = u >> 60
    lv = v >> 60
    wu = u & ((1 << 60) - 1)
    wv = v & ((1 << 60) - 1)
    return ((lu + lv) << 60) | (wu << (5 * lv)) | wv


def v2_unpack_dist(packed: int, top: int) -> tuple[int, ...]:
    ln = packed >> 60
    body = packed & ((1 << 60) - 1)
    letters: list[int] = []
    for _ in range(ln):
        c = body & 31
        if c > top:
            v2_fail(f"Letter {c} > top={top} in template word")
        letters.append(top - c)
        body >>= 5
    return tuple(letters)


def v2_poly_prod_trunc(p: list[int], q: list[int], cap: int) -> list[int]:
    if not p or not q:
        return []
    raw: list[int] = []
    for u in p:
        lu = u >> 60
        rem = cap - lu
        if rem < 0:
            continue
        for v in q:
            if (v >> 60) <= rem:
                raw.append(v2_pack_concat(u, v))
    return v2_dedup_xor(raw)


def v2_collect_bounded_splits(b: int, cap: int) -> list[int]:
    """Iterative dynamic-programming enumeration of 0 < i < b with popcount(i)+popcount(b-i) <= cap."""
    blen = b.bit_length()
    # states maps (carry, cost_used) -> list of partial i values
    states: dict[tuple[int, int], list[int]] = {(0, 0): [0]}
    for k in range(blen):
        bk = (b >> k) & 1
        rem_b = b >> (k + 1)
        nxt: dict[tuple[int, int], list[int]] = {}
        bit_val = 1 << k
        for (carry, used), vals in states.items():
            for xi in (0, 1):
                for xj in (0, 1):
                    s = xi + xj + carry
                    if (s & 1) != bk:
                        continue
                    nu = used + xi + xj
                    if nu > cap:
                        continue
                    nc = s >> 1
                    after_rem = rem_b - nc
                    if after_rem < 0 or after_rem.bit_count() > cap - nu:
                        continue
                    key = (nc, nu)
                    bucket = nxt.get(key)
                    if bucket is None:
                        bucket = []
                        nxt[key] = bucket
                    if xi:
                        for v in vals:
                            bucket.append(v | bit_val)
                    else:
                        bucket.extend(vals)
        states = nxt
    out: list[int] = []
    for (carry, _), vals in states.items():
        if carry == 0:
            for v in vals:
                if 0 < v < b:
                    out.append(v)
    return out


def v2_build_templates_bottom_up(deg_max: int) -> tuple[list[list[tuple[int, ...]]], dict[tuple[int, int, int], frozenset[int]]]:
    """
    Build all 7 D=10 templates bottom-up via the exact paired series-inversion system:
      pc(b)  = initial(b) + sum_{0<i<b, bit(low(b), i)} pc(i) * inv(b-i)
      inv(b) = initial(b) + sum_{0<i<b, not bit(low(b), i)} pc(i) * inv(b-i)
    computing ONLY reachable (kind, b, cap) states in topological order of increasing b!
    """
    if deg_max != 10:
        v2_fail(f"Expected deg_max=10, got {deg_max}")
    # Step 1: Discover needed (b, cap) for pc (kind 0) and inv (kind 1) via explicit stack
    needed: set[tuple[int, int, int]] = set()
    roots: list[tuple[int, int, int]] = []
    for j in range(deg_max - 3):
        a = 1 << (deg_max + j)
        b = (1 << deg_max) * (3 * (1 << j) + 1)
        roots.append((a, b, deg_max))

    split_cache: dict[tuple[int, int], list[int]] = {}

    def get_splits(b: int, cap: int) -> list[int]:
        key = (b, cap)
        res = split_cache.get(key)
        if res is None:
            res = v2_collect_bounded_splits(b, cap)
            split_cache[key] = res
        return res

    stack: list[tuple[int, int, int]] = []
    for a, b, cap in roots:
        if (a & b) == a:
            st = (0, b, cap)
            if st not in needed:
                needed.add(st)
                stack.append(st)
        for i in get_splits(b, cap):
            if (a & i) == a:
                oi = i.bit_count()
                oj = (b - i).bit_count()
                st0 = (0, i, cap - oj)
                st1 = (1, b - i, cap - oi)
                if st0 not in needed:
                    needed.add(st0)
                    stack.append(st0)
                if st1 not in needed:
                    needed.add(st1)
                    stack.append(st1)

    while stack:
        kind, b, cap = stack.pop()
        if b.bit_count() > cap:
            continue
        lb = b & -b
        if kind == 0 and b == lb:
            continue
        for i in get_splits(b, cap):
            use = ((lb & i) == lb) if kind == 0 else ((lb & i) != lb)
            if not use:
                continue
            oi = i.bit_count()
            oj = (b - i).bit_count()
            st0 = (0, i, cap - oj)
            st1 = (1, b - i, cap - oi)
            if st0 not in needed:
                needed.add(st0)
                stack.append(st0)
            if st1 not in needed:
                needed.add(st1)
                stack.append(st1)

    # Step 2: Evaluate all needed (kind, b, cap) strictly bottom-up by increasing b!
    order = sorted(needed, key=lambda x: (x[1], x[0], x[2]))
    table: dict[tuple[int, int, int], list[int]] = {}
    for kind, b, cap in order:
        if b.bit_count() > cap:
            table[(kind, b, cap)] = []
            continue
        lb = b & -b
        if kind == 0 and b == lb:
            table[(kind, b, cap)] = [(1 << 60) | (b.bit_length() - 1)]
            continue
        acc: list[int] = [(1 << 60) | (b.bit_length() - 1)] if b == lb else []
        for i in get_splits(b, cap):
            use = ((lb & i) == lb) if kind == 0 else ((lb & i) != lb)
            if not use:
                continue
            oi = i.bit_count()
            oj = (b - i).bit_count()
            lp = table[(0, i, cap - oj)]
            if not lp:
                continue
            rp = table[(1, b - i, cap - oi)]
            if not rp:
                continue
            acc = v2_xor_merge(acc, v2_poly_prod_trunc(lp, rp, cap))
        table[(kind, b, cap)] = acc

    # Step 3: Extract the 7 root templates words0..words6
    raw_words: list[list[tuple[int, ...]]] = []
    for j, (a, b, cap) in enumerate(roots):
        acc = list(table[(0, b, cap)]) if (a & b) == a else []
        for i in get_splits(b, cap):
            if (a & i) != a:
                continue
            oi = i.bit_count()
            oj = (b - i).bit_count()
            lp = table[(0, i, cap - oj)]
            if not lp:
                continue
            rp = table[(1, b - i, cap - oi)]
            if not rp:
                continue
            acc = v2_xor_merge(acc, v2_poly_prod_trunc(lp, rp, cap))
        top = deg_max + j
        decoded = sorted(v2_unpack_dist(pk, top) for pk in acc)
        for w in decoded:
            if not (j + 4 <= len(w) <= deg_max):
                v2_fail(f"Template {j} bad word length {len(w)}")
        raw_words.append(decoded)

    # Check degree <= 8 projection against pinned Lean Eight/Raw/Data.lean digest
    d8_proj = [sorted([list(w) for w in raw_words[j] if len(w) <= 8]) for j in range(5)]
    d8_digest = hashlib.sha256(json.dumps(d8_proj, separators=(",", ":")).encode("utf-8")).hexdigest()
    if d8_digest != PINNED_LEAN_D8_DIGEST:
        v2_fail(f"D<=8 projection digest mismatch: {d8_digest}")

    # Step 4: Index all 49 cyclic translates by (s, j, word_len) -> frozenset of base-7 codes
    folded_idx: dict[tuple[int, int, int], frozenset[int]] = {}
    for s in range(7):
        for j in range(deg_max - 3):
            by_len: dict[int, list[int]] = {m: [] for m in range(4, deg_max + 1)}
            for w in raw_words[j]:
                code = 0
                for c in w:
                    code = code * 7 + ((s + c) % 7)
                by_len[len(w)].append(code)
            for m in range(4, deg_max + 1):
                folded_idx[(s, j, m)] = frozenset(v2_dedup_xor(by_len[m]))
    return raw_words, folded_idx


def v2_encode_base7(w: list[int], expected_deg: int) -> int:
    if not isinstance(w, list) or len(w) != expected_deg:
        v2_fail(f"Word length mismatch: expected {expected_deg}")
    code = 0
    for c in w:
        if not v2_is_int(c) or not (0 <= c < 7):
            v2_fail(f"Invalid residue letter {c}")
        code = code * 7 + c
    return code


def v2_base7_mul(p: list[int], dp: int, q: list[int], dq: int) -> list[int]:
    shift = POW7[dq]
    raw = [u * shift + v for u in p for v in q]
    return v2_dedup_xor(raw)


def v2_base7_br(p: list[int], dp: int, q: list[int], dq: int) -> list[int]:
    return v2_xor_merge(v2_base7_mul(p, dp, q, dq), v2_base7_mul(q, dq, p, dp))


def v2_base7_iter(m: int) -> list[int]:
    if not v2_is_int(m) or not (0 <= m <= 8):
        v2_fail(f"iter m={m} out of [0, 8]")
    r = (-m) % 7
    cur = [r * 7 + r]
    cur_d = 2
    for k in range(m - 1, -1, -1):
        cur = v2_base7_br([(-k) % 7], 1, cur, cur_d)
        cur_d += 1
    return cur


def v2_context_cancel(
    probe_codes: list[int],
    deg: int,
    folded_idx: dict[tuple[int, int, int], frozenset[int]],
    n_templates: int,
) -> bool:
    """Context-grouped cancellation verification over base-7 integer codes."""
    if not probe_codes or len(probe_codes) != len(set(probe_codes)):
        return False
    if not (1 <= deg <= 10):
        return False
    if deg < 4:
        return True
    # Group probe codes by (prefix_len i, suffix_len k, prefix_code, suffix_code) -> list of middle codes!
    for mid_len in range(4, deg + 1):
        rem = deg - mid_len
        for i in range(rem + 1):
            k = rem - i
            mod_suf = POW7[k]
            mod_mid = POW7[mid_len]
            groups: dict[tuple[int, int], list[int]] = {}
            for code in probe_codes:
                suf = code % mod_suf
                hi = code // mod_suf
                mid = hi % mod_mid
                pref = hi // mod_mid
                key = (pref, suf)
                bucket = groups.get(key)
                if bucket is None:
                    groups[key] = [mid]
                else:
                    bucket.append(mid)
            for s in range(7):
                for j in range(n_templates):
                    fset = folded_idx[(s, j, mid_len)]
                    if not fset:
                        continue
                    for mids in groups.values():
                        parity = 0
                        for mv in mids:
                            if mv in fset:
                                parity ^= 1
                        if parity != 0:
                            return False
    return True


def v2_sorted_pair_mod2(xs: list[int], ys: list[int]) -> int:
    """Count |xs intersect ys| mod 2 on two strictly ascending lists in O(|xs| + |ys|)."""
    i = 0
    j = 0
    nx = len(xs)
    ny = len(ys)
    par = 0
    while i < nx and j < ny:
        a = xs[i]
        b = ys[j]
        if a < b:
            i += 1
        elif b < a:
            j += 1
        else:
            par ^= 1
            i += 1
            j += 1
    return par


def v2_audit_double_frame(
    frame: dict,
    folded_idx: dict[tuple[int, int, int], frozenset[int]],
    n_templates: int,
) -> tuple[int, ...]:
    slots = frame["slots"]
    if not isinstance(slots, list) or not slots:
        v2_fail("Empty Double frame")
    polys: list[list[int]] = []
    degs: list[int] = []
    probes: list[list[int]] = []
    for idx, sl in enumerate(slots):
        deg = sl["deg"]
        expr = sl["expr"]
        if not v2_is_int(deg) or not isinstance(expr, list) or len(expr) < 2:
            v2_fail(f"Double slot {idx} malformed")
        op = expr[0]
        if op == "gen":
            if len(expr) != 2 or expr[1] not in (0, 1):
                v2_fail(f"Double slot {idx} invalid generator")
            poly = [expr[1]]
            exp_d = 1
        elif op == "sq":
            if len(expr) != 2 or not v2_is_int(expr[1]) or not (0 <= expr[1] < idx):
                v2_fail(f"Double slot {idx} invalid sq ref")
            r = expr[1]
            poly = v2_base7_mul(polys[r], degs[r], polys[r], degs[r])
            exp_d = 2 * degs[r]
        elif op == "br":
            if len(expr) != 3 or not v2_is_int(expr[1]) or not v2_is_int(expr[2]):
                v2_fail(f"Double slot {idx} invalid br")
            r1, r2 = expr[1], expr[2]
            if not (0 <= r1 < idx and 0 <= r2 < idx):
                v2_fail(f"Double slot {idx} br ref out of range")
            poly = v2_base7_br(polys[r1], degs[r1], polys[r2], degs[r2])
            exp_d = degs[r1] + degs[r2]
        else:
            v2_fail(f"Double slot {idx} unknown op {op}")
        if deg != exp_d or not (1 <= deg <= 10) or not poly:
            v2_fail(f"Double slot {idx} degree/zero check failed")
        pr_raw = sl["probe"]
        if not isinstance(pr_raw, list) or not pr_raw:
            v2_fail(f"Double slot {idx} empty probe")
        pr_codes = [v2_encode_base7(w, deg) for w in pr_raw]
        if not v2_context_cancel(pr_codes, deg, folded_idx, n_templates):
            v2_fail(f"Double probe {idx} failed context cancel")
        pr_codes.sort()
        polys.append(poly)
        degs.append(deg)
        probes.append(pr_codes)

    n = len(slots)
    for i in range(n):
        di = degs[i]
        pi = probes[i]
        for k in range(n):
            val = v2_sorted_pair_mod2(pi, polys[k]) if di == degs[k] else 0
            if val != (1 if i == k else 0):
                v2_fail(f"Double identity pairing failed at ({i}, {k})")
    return tuple(degs)


def v2_audit_side_frame(
    frame: dict,
    folded_idx: dict[tuple[int, int, int], frozenset[int]],
    n_templates: int,
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    max_m = frame["max_m"]
    if not v2_is_int(max_m) or max_m != 8:
        v2_fail(f"Side max_m must be 8, got {max_m}")
    counts = tuple(frame["counts"])
    slots = frame["slots"]
    if len(counts) != max_m + 1 or counts[-1] != len(slots):
        v2_fail("Side counts mismatch")
    for v in range(max_m):
        if not (0 < counts[v] <= counts[v + 1]):
            v2_fail("Side counts not monotonic")
    polys: list[list[int]] = []
    degs: list[int] = []
    mvs: list[int] = []
    probes: list[list[int]] = []
    for idx, sl in enumerate(slots):
        deg = sl["deg"]
        mv = sl["min_v"]
        expr = sl["expr"]
        if not v2_is_int(deg) or not v2_is_int(mv) or not (0 <= mv <= max_m):
            v2_fail(f"Side slot {idx} bad metadata")
        if not isinstance(expr, list) or not expr:
            v2_fail(f"Side slot {idx} bad expr")
        op = expr[0]
        if op == "b":
            if len(expr) != 1:
                v2_fail("bad b expr")
            poly = [1]
            exp_d = 1
            req_v = 0
        elif op == "iter":
            if len(expr) != 2 or not v2_is_int(expr[1]) or not (0 <= expr[1] <= max_m):
                v2_fail(f"Side slot {idx} bad iter")
            m = expr[1]
            poly = v2_base7_iter(m)
            exp_d = m + 2
            req_v = m
        elif op == "sq":
            if len(expr) != 2 or not v2_is_int(expr[1]) or not (0 <= expr[1] < idx):
                v2_fail(f"Side slot {idx} bad sq")
            r = expr[1]
            poly = v2_base7_mul(polys[r], degs[r], polys[r], degs[r])
            exp_d = 2 * degs[r]
            req_v = mvs[r]
        elif op == "br":
            if len(expr) != 3 or not v2_is_int(expr[1]) or not v2_is_int(expr[2]):
                v2_fail(f"Side slot {idx} bad br")
            r1, r2 = expr[1], expr[2]
            if not (0 <= r1 < idx and 0 <= r2 < idx):
                v2_fail(f"Side slot {idx} br ref out of range")
            poly = v2_base7_br(polys[r1], degs[r1], polys[r2], degs[r2])
            exp_d = degs[r1] + degs[r2]
            req_v = max(mvs[r1], mvs[r2])
        else:
            v2_fail(f"Side slot {idx} unknown op {op}")
        if deg != exp_d or not (1 <= deg <= 10) or not poly:
            v2_fail(f"Side slot {idx} deg/zero failed")
        if mv < req_v or idx >= counts[mv]:
            v2_fail(f"Side slot {idx} min_v placement invalid")
        for v in range(mv):
            if idx < counts[v]:
                v2_fail(f"Side slot {idx} used prematurely at v={v}")
        pr_codes = [v2_encode_base7(w, deg) for w in sl["probe"]]
        if not v2_context_cancel(pr_codes, deg, folded_idx, n_templates):
            v2_fail(f"Side probe {idx} failed context cancel")
        pr_codes.sort()
        polys.append(poly)
        degs.append(deg)
        mvs.append(mv)
        probes.append(pr_codes)

    n = len(slots)
    for i in range(n):
        di = degs[i]
        pi = probes[i]
        for k in range(n):
            val = v2_sorted_pair_mod2(pi, polys[k]) if di == degs[k] else 0
            if val != (1 if i == k else 0):
                v2_fail(f"Side identity pairing failed at ({i}, {k})")
    return tuple(degs), counts


def v2_weight_fn(j: int, m: int) -> int:
    return (m >> j) + (m & ((1 << j) - 1)).bit_count()


def v2_audit_cut_pure_int(
    cut: dict,
    double_degs: tuple[int, ...],
    side_degs: tuple[int, ...],
    side_counts: tuple[int, ...],
) -> dict:
    for k in ("t_num", "t_den", "p0", "period", "occupied_per_period", "weight_shift", "cut_a", "cut_b", "bound_num", "bound_den"):
        if not v2_is_int(cut[k]):
            v2_fail(f"Cut field {k} must be int")
    t_rat = v2_rat_norm(cut["t_num"], cut["t_den"])
    if not (0 < t_rat[0] < t_rat[1]):
        v2_fail("t must satisfy 0 < t < 1")
    p0 = cut["p0"]
    gaps = tuple(cut["gaps"])
    if p0 != 9 or not gaps or any((not v2_is_int(g)) or not (1 <= g <= 9) for g in gaps):
        v2_fail("Invalid p0 or gap bounds (require p0=9, 1<=g<=9)")

    P = sum(gaps)
    r_cnt = len(gaps)
    w_shift = P - r_cnt
    if P != cut["period"] or r_cnt != cut["occupied_per_period"] or w_shift != cut["weight_shift"] or w_shift <= 0:
        v2_fail("Cut period metadata inconsistent")

    pos = [p0]
    for g in gaps[:-1]:
        pos.append(pos[-1] + g)
    if pos[-1] + gaps[-1] != p0 + P or pos[-1] > P:
        v2_fail("Bit positions inconsistent with period")

    b_un = (1 << P) - 1
    num3 = sum(1 << (P - p) for p in pos)
    a_un = 3 * b_un - num3
    if not (2 * b_un < a_un < 3 * b_un):
        v2_fail("Cut not in (2, 3)")
    if not (767 * b_un <= 256 * a_un):
        v2_fail("Cut below 767/256 required for degree 10")
    if (b_un - num3).bit_count() != w_shift:
        v2_fail("Weight shift popcount mismatch")

    # Cross-check exact reduced z and bound via integer cross-multiplication!
    if a_un * cut["cut_b"] != cut["cut_a"] * b_un:
        v2_fail("cut_a/cut_b cross-multiplication mismatch")
    if cut["bound_num"] * 7 * (a_un + b_un) != cut["bound_den"] * 10 * b_un:
        v2_fail("bound_num/bound_den != 10 / (7*(1 + a/b))")

    # Full 2-period entry verification
    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    offsets = [p - p0 for p in pos]
    base_end = p0 + 1 + P
    second_end = p0 + 1 + 2 * P

    entries: list[tuple[int, int]] = [(0, 4)]
    for jj in range(1, second_end):
        lo = (a_un * (1 << jj)) // b_un + 1
        hi = (a_un * ((1 << jj) + 1)) // b_un
        for m in range(lo, hi + 1):
            if (m & 1) == 1:
                entries.append((jj, m))
    eset = set(entries)
    seen_codes = set()
    for jj, m in entries:
        if jj < p0 + 1 and 3 * (1 << jj) < m:
            code = ("I", jj)
            is_anc = False
            shift = jj + 4
            p_val = p0 - jj
            raw_ord = 4
            lvl = jj
        else:
            s = 1 if a_un * (1 << jj) < b_un * (m - 1) else 0
            iv = jj - (p0 + s)
            if iv < 0:
                v2_fail(f"Negative index at ({jj}, {m})")
            np, rem = divmod(iv, P)
            idx = 0
            for k in range(r_cnt):
                if offsets[k] <= rem:
                    idx = k
            aoff = rem + p0 + s - pos[idx]
            if not (0 <= aoff <= gaps[idx]):
                v2_fail(f"Bad aoff={aoff}")
            is_anc = (aoff == 0)
            code = ("P", np, idx, aoff)
            shift = w_shift * np + d_list[idx] + (0 if is_anc else aoff + 1)
            p_val = gaps[idx] - aoff
            raw_ord = w_shift * np + d_list[idx] + (0 if is_anc else 1)
            lvl = P * np + pos[idx] + aoff
        if code in seen_codes:
            v2_fail(f"Duplicate code {code}")
        seen_codes.add(code)
        hw = v2_weight_fn(jj, m)
        if lvl != jj or raw_ord != hw:
            v2_fail(f"Level/rawOrder mismatch at ({jj}, {m})")
        if (not is_anc) != (a_un * (1 << jj) < b_un * (m - 1)):
            v2_fail(f"Anchor flag mismatch at ({jj}, {m})")
        if is_anc:
            if not (jj > 0 and (m & 1) == 1 and m < 3 * (1 << jj) and hw == shift and shift >= 11):
                v2_fail(f"Anchor check failed at ({jj}, {m})")
        else:
            diff = b_un * (m - 1) - a_un * (1 << jj)
            if not (m > 3 and 0 <= p_val <= 9 and diff > 0 and b_un < diff * (1 << p_val) < 2 * b_un):
                v2_fail(f"Companion check failed at ({jj}, {m})")
            if v2_weight_fn(jj, m - 3) + 3 != shift:
                v2_fail(f"Companion coin weight mismatch at ({jj}, {m})")
        if jj >= p0 + 1 and not (2 * (1 << jj) <= m - 3 and m < 3 * (1 << jj)):
            v2_fail(f"Late invariant failed at ({jj}, {m})")
        if p0 + 1 <= jj < base_end:
            jj2 = jj + P
            m2 = m + (1 << jj) * a_un
            if (jj2, m2) not in eset:
                v2_fail(f"Periodic image missing for ({jj}, {m})")
            if v2_weight_fn(jj2, m2) != hw + w_shift:
                v2_fail(f"weight_shift failed at ({jj}, {m})")
            if v2_weight_fn(jj2, m2 - 3) != v2_weight_fn(jj, m - 3) + w_shift:
                v2_fail(f"coin_shift failed at ({jj}, {m})")
            if b_un * (m2 - 1) - a_un * (1 << jj2) != b_un * (m - 1) - a_un * (1 << jj):
                v2_fail(f"distance_shift failed at ({jj}, {m})")
        tnum = 4 if jj == 0 else (3 * (1 << jj) + 1)
        if m != tnum and hw < 11:
            v2_fail(f"Non-Three.num weight {hw} < 11 at ({jj}, {m})")

    # Pure-integer rational evaluation of 1 - 3*t + 7*R < 0
    one = (1, 1)
    t_pows = [v2_rat_pow(t_rat, k) for k in range(max(45, w_shift + 5))]
    h_rat = v2_rat_mul(v2_rat_add(one, t_pows[1]), v2_rat_add(one, t_pows[2]))
    a_rat = one
    for d in double_degs:
        a_rat = v2_rat_mul(a_rat, v2_rat_add(one, t_pows[d]))

    max_k = max(p0, max(gaps))
    H_rats: list[tuple[int, int]] = []
    for v in range(max_k + 1):
        cnt = side_counts[min(v, len(side_counts) - 1)]
        pr = one
        for i in range(cnt):
            pr = v2_rat_mul(pr, v2_rat_add(one, t_pows[side_degs[i]]))
        H_rats.append(pr)

    inv_h = v2_rat_inv(h_rat)
    inv_a = v2_rat_inv(a_rat)
    u0 = v2_rat_mul(t_pows[1], v2_rat_add(v2_rat_mul(v2_rat_sub(one, t_pows[1]), inv_a), v2_rat_mul(t_pows[1], inv_h)))
    u_rats = [u0]
    pref = (0, 1)
    for k in range(max_k):
        inv_Hk = v2_rat_inv(H_rats[k])
        uk1 = v2_rat_add(v2_rat_add(inv_h, pref), v2_rat_mul(t_pows[2 * k + 3], inv_Hk))
        u_rats.append(uk1)
        pref = v2_rat_add(pref, v2_rat_mul(t_pows[2 * k + 2], inv_Hk))

    cstar = v2_rat_sub(one, v2_rat_mul(v2_rat_mul(v2_rat_sub(one, t_pows[1]), t_pows[3]), inv_h))
    if cstar[0] <= 0 or any(ur[0] <= 0 for ur in u_rats):
        v2_fail("Non-positive cstar or u_k")

    # Compute period_price directly by summing anchor + companion Code.price entries
    init_p = (0, 1)
    for j in range(p0 + 1):
        init_p = v2_rat_add(init_p, v2_rat_mul(t_pows[j + 4], u_rats[p0 - j]))

    per_p = (0, 1)
    for idx, g in enumerate(gaps):
        db = d_list[idx]
        per_p = v2_rat_add(per_p, v2_rat_mul(v2_rat_pow(t_rat, db), cstar))
        for a_off in range(1, g + 1):
            per_p = v2_rat_add(per_p, v2_rat_mul(v2_rat_pow(t_rat, db + a_off + 1), u_rats[g - a_off]))

    denom = v2_rat_sub(one, t_pows[w_shift])
    if denom[0] <= 0:
        v2_fail("1 - t^weight_shift <= 0")
    R_rat = v2_rat_add(init_p, v2_rat_mul(per_p, v2_rat_inv(denom)))
    score = v2_rat_add(v2_rat_sub(one, v2_rat_mul((3, 1), t_pows[1])), v2_rat_mul((7, 1), R_rat))
    if score[0] >= 0:
        v2_fail(f"Score >= 0: {v2_rat_str(score, 20)}")

    bound_rat = v2_rat_norm(cut["bound_num"], cut["bound_den"])
    return {
        "score": score,
        "bound": bound_rat,
        "z": v2_rat_norm(a_un, b_un),
        "entries": len(entries),
    }


def v2_run_certificate(cert: dict, cached_templates=None) -> dict:
    meta = cert["meta"]
    deg_max = meta["degree"]
    if not v2_is_int(deg_max) or deg_max != 10:
        v2_fail("meta.degree must be 10")
    if meta["cut_floor_num"] != 767 or meta["cut_floor_den"] != 256:
        v2_fail("meta cut_floor must be 767/256")
    if cached_templates is None:
        raw_words, folded_idx = v2_build_templates_bottom_up(deg_max)
    else:
        raw_words, folded_idx = cached_templates
    d10_digest = hashlib.sha256(json.dumps([[list(w) for w in ws] for ws in raw_words], separators=(",", ":")).encode("utf-8")).hexdigest()
    if meta["d8_templates_sha256"] != PINNED_LEAN_D8_DIGEST or meta["d10_templates_sha256"] != d10_digest:
        v2_fail("Template SHA-256 metadata mismatch")

    n_templates = deg_max - 3
    d_degs = v2_audit_double_frame(cert["double_frame"], folded_idx, n_templates)
    s_degs, s_counts = v2_audit_side_frame(cert["side_frame"], folded_idx, n_templates)
    out = v2_audit_cut_pure_int(cert["cut"], d_degs, s_degs, s_counts)
    out["double_slots"] = len(d_degs)
    out["side_slots"] = len(s_degs)
    return out


def main() -> None:
    t0 = time.monotonic()
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.joinpath("cert_c33a_col2026.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=v2_forbid_float)
    res = v2_run_certificate(cert)

    # Pure integer cross-multiplication beat check against Tir2026-33a-v2
    bn, bd = res["bound"]
    tir_n, tir_d = 8578285004515230, 24005244262097521
    if not (bn * tir_d > tir_n * bd):
        v2_fail("Certified bound does not strictly beat Tir2026-33a-v2")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"[V2 PASS] Bottom-up formal series inversion rebuilt 7 D=10 templates (D<=8 SHA-256 verified)")
    print(f"[V2 PASS] Base-7 sorted-list XOR frames: Double={res['double_slots']} slots, Side={res['side_slots']} slots (m<=8)")
    print(f"[V2 PASS] Pure-int cut check: {res['entries']} entries across 2 periods, z={res['z'][0]}/{res['z'][1]}")
    print(f"[V2 PASS] Exact pure-int score: 1 - 3t + 7R = {v2_rat_str(res['score'], 20)} < 0")
    print(f"[V2 PASS] Exact A(2) LB:        {bn} / {bd} = {v2_rat_str(res['bound'], 20)}")
    print(f"[V2 PASS] Completed in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
