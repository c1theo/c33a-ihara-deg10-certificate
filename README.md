# Constant 33a (Binary Ihara Constant A(2)): Exact Degree-10 PBW Lower Bound

**Author:** Theo Coleman (`@c1theo`, BespokeWorks AI Ltd)
**Citation key:** `[Col2026-33a]`
**Date:** 30 December 2026
**Canonical Spec Parity: VERIFIED** (direct bit-for-bit replay against `spiderduckpig/binary-ihara` Lean 4 `Eight/Raw/Data.lean` and positive-control replays of `[SDP2026-33a]` and `[Tir2026-33a-v2]`)

## Certified Lower Bound

$$
A(2) \ge \frac{720575940379279350}{2016437848047353773} = 0.35735093004580294665\ldots
$$

### Comparison with Prior Bounds

| Record | Exact Rational Bound | Decimal Value | Gain vs Prior | Key Method |
| --- | --- | --- | --- | --- |
| `[SDP2026-33a]` | `16382 / 45843` | `0.357350086163645486...` | baseline | Lean 4 elliptic base, 5 Double + 22 Side (deg 8), period 13 (bit 22) |
| `[NW2026-33a]` | `3495250 / 9781023` | `0.357350146298602918...` | `+6.01e-8` | Re-optimized periodic cut (deg 8) |
| `[Tir2026-33a]` | `9007199254740990 / 25205528006163757` | `0.357350151623023747...` | `+5.32e-9` | Period-52 cut (bit 20, deg 8) |
| `[Tir2026-33a-v2]` | `8578285004515230 / 24005244262097521` | `0.357350456877445658...` | `+3.05e-7` | 40 Double + 28 Side (deg 8, `m <= 6`), period 54 (bit 18) |
| **`[Col2026-33a]` (this repo)** | **`720575940379279350 / 2016437848047353773`** | **`0.357350930045802946...`** | **`+4.73e-7`** | **Degree-10 lift (`767/256`), 86 Double + 51 Side (`m <= 8`), period 56 (bits 17 & 19)** |

## Structural Upgrades

1. **Exact Degree-10 Precision Lift (`767/256 <= z`, modulo `F_11`):** Every periodic cut with `p_0 = 9` satisfies `767 * b <= 256 * a`, lifting `Eight/Raw/Labels.lean` (`classify`) from `High.weight >= 9` (deg 8) to `High.weight >= 11` (deg 10) while remaining within `Three.Estimate`'s existing `12 <= N` hypothesis. Both independent verifiers derive all 7 exact degree-10 templates `words0..words6` from scratch via the paired-convolution recurrence of `Nine/Identities/Accuracy.lean` and cross-check the degree-`<= 8` projection bit-for-bit against Brian Yu's Lean `Eight/Raw/Data.lean` (`SHA-256 = 09c60e93b20916a7a07e6a73975fc2b5ed28c03b0b0d2037a3777d8d3dc41567`).
2. **Saturated 86-Slot Degree-10 `Double` PBW Frame:** Extends `ideal(z_0) + ideal(z_1)` from 40 slots (deg `<= 8`) to all 86 quotient-independent restricted Lie elements through degree 10 (`(2, 3, 2, 4, 3, 5, 7, 14, 17, 29)`), certified by sparse probes (max 9 words, 203 words total) passing `cancel` on all 49 cyclic translates `folded(s, j)` and exact `86 x 86` identity pairing over `F_2`.
3. **Saturated 51-Slot Degree-10 `Side` PBW Frame (`m <= min(v, 8)`):** Extends `sideWith(8, v) + ideal(z_1)` from 28 slots (`[6, 12, 18, 22, 25, 27, 28]`) to all 51 nested restricted Lie elements through degree 10 (`[6, 15, 26, 35, 41, 45, 48, 50, 51]`), valid under `Eight/Discount.lean` (`discountWith`) and `Eight/Kernel.lean` / `Eight/Back.lean` (`m <= v < p <= 9 < 10 <= k`), certified by ultra-sparse probes (max 2 words, 67 words total) and exact `51 x 51` identity pairing over `F_2`.
4. **Period-56 Binary Cut Unlocking Bits 17 and 19:** `p_0 = 9`, `t = 481 / 1115`, `gaps = [3, 1, 4, 2, 4, 1, 3, 4, 2, 1, 3, 4, 3, 3, 3, 2, 4, 9]` (`P = 56`, `r = 18`, `weight_shift = 38`, `max(gaps) = 9 <= 9`), certifying `1 - 3t + 7R = -2.542249...e-15 < 0`.

## Files

- `cert_c33a_col2026.json` (`11.7 KB`): Exact integer-only certificate containing cut parameters, pinned template digests, 86 Double ASTs/probes, and 51 Side ASTs/probes. Zero float literals.
- `verify_c33a_v1.py`: Standalone zero-float, zero-`ast.Div`, zero-`assert` pure Python 3 stdlib verifier (recursive `Nine/Identities` bit-carry split DFS + set-XOR Lie algebra + `Fraction` recurrence).
- `verify_c33a_v2.py`: Algorithmically orthogonal standalone verifier (zero shared non-`main` helper names with V1; bottom-up formal power series inversion `P * P^(-1) = 1`, base-7 integer-encoded sorted-list XOR merge, context-grouped `cancel`, and pure-`int` rational arithmetic with zero `fractions` import).
- `audit_verifiers_ast.py`: Strict AST auditor enforcing 0 float literals, 0 `float()` calls, 0 `ast.Div` (`/`), 0 `assert`, 0 banned imports, and 0 shared non-`main` helper names between V1 and V2.
- `test_negative_controls.py`: 16 hostile adversarial controls (`NC00..NC15`) verifying that both V1 and V2 reject every planted mutation on its exact intended mathematical/algebraic guard.
- `verify_check0_parity.py`: Direct parity cross-check against Brian Yu's Lean `Eight/Raw/Data.lean`, exact positive-control replays of `[SDP2026-33a]` and `[Tir2026-33a-v2]`, and 100-decimal-digit `Decimal` cross-check.
- `PROOF.md`: Full mathematical proof referencing the upstream Lean 4 theorems.
- `SHA256SUMS.txt`: Cryptographic manifest of all repository artifacts.
- `LICENSE` and `NOTICE`: Apache-2.0 license and upstream attribution notice.

## Independent Verification

All verifiers use the Python 3 standard library only and run cleanly under strict isolated, optimized, warning-as-error flags (`-B -O -I -S -W error`):

```bash
python3 -B -O -I -S -W error audit_verifiers_ast.py
python3 -B -O -I -S -W error verify_c33a_v1.py
python3 -B -O -I -S -W error verify_c33a_v2.py
python3 -B -O -I -S -W error test_negative_controls.py
python3 -B verify_check0_parity.py
```

Expected runtimes on a standard desktop CPU: V1 `~4.3 s`, V2 `~5.8 s`, 16/16 negative controls `~17 s`, total `< 30 s`, `< 150 MB` RAM.

## Attribution & Acknowledgments

This work builds directly on the Lean 4 formalization of Brian Yu (`[SDP2026-33a]`, `https://github.com/spiderduckpig/binary-ihara`, Apache-2.0, commit `7e4ddc8ab6fab79b7819471c993e946e16a5ea4d`) and the degree-8 PBW frame extensions of Nakul Tiruviluamala (`[Tir2026-33a-v2]`, `https://github.com/theslyprofessor/opt-certs-2026-12`, commit `0591637`). See `NOTICE` for full upstream notices.

Prepared with AI assistance under the direction, review, and verification of Theo Coleman (`@c1theo`, BespokeWorks AI Ltd). Independent third-party replay is welcomed.
