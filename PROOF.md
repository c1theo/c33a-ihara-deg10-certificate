# Proof of $A(2) \ge \frac{720575940379279350}{2016437848047353773}$ (Constant 33a)

**Author:** Theo Coleman (`@c1theo`, BespokeWorks AI Ltd)
**Date:** 30 December 2026
**Citation key:** `[Col2026-33a]`
**Canonical Spec Parity: VERIFIED** (direct bit-for-bit parity against `spiderduckpig/binary-ihara` Lean 4 `Eight/Raw/Data.lean` and positive-control replays of `[SDP2026-33a]` and `[Tir2026-33a-v2]`)

## 1. Main Theorem

Let $A(2) = \limsup_{g \to \infty} N_2(g) / g$ denote the Ihara constant over $\mathbb{F}_2$ (Constant 33a in `teorth/optimizationproblems`). Then

$$
A(2) \ge \frac{720575940379279350}{2016437848047353773} = 0.35735093004580294665\ldots
$$

This strictly improves the previous best lower bound `8578285004515230 / 24005244262097521` (`0.357350456877445658...`, `[Tir2026-33a-v2]`) by `+4.731683572e-7` (1.28x the prior step from `[SDP2026-33a]` `16382 / 45843` to `[Tir2026-33a-v2]`).

## 2. Base Lean-Formalized Framework

We build directly on the Lean 4 elliptic-base and restricted-Lie PBW framework of Brian Yu (`[SDP2026-33a]`, `spiderduckpig/binary-ihara` commit `7e4ddc8ab6fab79b7819471c993e946e16a5ea4d`) and the full-frame PBW extensions of Nakul Tiruviluamala (`[Tir2026-33a-v2]`, `theslyprofessor/opt-certs-2026-12` commit `0591637`).

Over the elliptic curve $y^2 + y = x^3 + x$ over $\mathbb{F}_2$ (which has 5 split rational points and 1 wildly ramified degree-7 place above $x^7 + x + 1$), `UnitDistance.Ihara.Three.layers` (`Three/Criterion.lean`) establishes that for any rational cut $z = a/b \in (2, 3)$, parameter $0 < t < 1$, and local weighted cost bound $R > 0$ satisfying `Three.Estimate cut t R` and

$$
1 - 3t + 7R < 0,
$$

there exist smooth projective curves over $\mathbb{F}_2$ of arbitrarily large degree $d$ with at least $5d$ rational points and genus $g \le 1 + \frac{7}{2}(1 + z) d$, giving

$$
A(2) \ge \frac{5}{\frac{7}{2}(1 + z)} = \frac{10}{7(1 + z)}.
$$

Importantly, `Three.Estimate` (`Three/Criterion.lean`, line 30) quantifies over $N \ge 12$ (`12 <= N`), so any precision $D \le 12$ is already compatible with `Three.layers` without changing the asymptotic threshold `n_0 = 12`.

## 3. Degree-10 Precision Lift ($z \ge 767 / 256$)

Earlier works (`[SDP2026-33a]`, `[NW2026-33a]`, `[Tir2026-33a]`, `[Tir2026-33a-v2]`) worked modulo the filtration layer $F_9$ (degree $\le 8$), which only requires $z \ge 191 / 64 = 3 - 2^{-6}$. Within degree $\le 8$, both the `Double` frame (40 slots) and `Side` frame (28 slots) are mathematically saturated modulo the five templates `words0..words4`.

We observe that every periodic binary cut with initial bit $p_0 = 9$ automatically satisfies

$$
3 - z < \sum_{k=9}^{\infty} 2^{-k} = 2^{-8} = \frac{1}{256},
$$

and therefore satisfies the sharper cut floor

$$
\frac{767}{256} \le z \quad \Longleftrightarrow \quad 767 b \le 256 a.
$$

### Lemma 3.1 (Sharp Classification Modulo $F_{11}$)

Assume $767 b \le 256 a$ and $a < 3b$. For every label $(j, m)$ of `High.label C N j m`, either $m = \operatorname{Three.num}(j)$ or $\operatorname{High.weight}(j, m) \ge 11$.

**Proof.** This is the exact degree-10 analogue of `UnitDistance.Ihara.Eight.Raw.classify` (`Eight/Raw/Labels.lean`). If $(j, m) = (0, 4)$, then $m = \operatorname{Three.num}(0)$. Otherwise $j > 0$, $m$ is odd, and $a \cdot 2^j < b \cdot m \le a \cdot (2^j + 1)$.
- If $m \ge 3 \cdot 2^j$, then $b \cdot m < 3b(2^j + 1)$, hence $m < 3 \cdot 2^j + 3$. Since $m$ is odd and $2^j$ is even, $m = 3 \cdot 2^j + 1 = \operatorname{Three.num}(j)$.
- If $m < 3 \cdot 2^j$, multiplying $767 b \le 256 a$ by $2^j$ and combining with $a \cdot 2^j < b \cdot m$ gives $767 \cdot 2^j < 256 m$. Since $m \le 3 \cdot 2^j - 1$, this forces $256 < 2^j$, so $j = 8 + k$ with $k \ge 1$. Writing $m = 2 \cdot 2^j + 255 \cdot 2^k + v$ with $0 < v < 2^k$, the bit blocks $255 \cdot 2^k$ and $v$ are disjoint, so

$$
\operatorname{High.weight}(j, m) = 2 + \operatorname{ones}(255) + \operatorname{ones}(v) = 2 + 8 + \operatorname{ones}(v) \ge 11. \quad \square
$$

### Lemma 3.2 (Exact Degree-10 Reversed Taylor Templates `words0..words6`)

By `UnitDistance.Ihara.Three.scale_depth` (`Three/RawOrder.lean`), for every $j \ge 7$ the `Three.num(j)` equation already lies in $F_{j+4} \subseteq F_{11}$. For $0 \le j \le 6$, since $N \ge 12 \ge 10$ and $2^{10} \cdot (3 \cdot 2^j + 1) \le 197{,}632 < 2^{32}$, the exact paired-convolution recurrence of `UnitDistance.Ihara.Nine.Identities.Fast.accurate` (`Nine/Identities/Accuracy.lean`, `Inverse.lean`, `Product.lean`) computes the seven exact reversed templates `words0..words6` modulo $F_{11}$:

| Template | Min len | Max len | Word count (deg <= 8) | Word count (deg <= 10) |
| --- | --- | --- | --- | --- |
| `words0` | 4 | 10 | 302 | 4,630 |
| `words1` | 5 | 10 | 316 | 5,092 |
| `words2` | 6 | 10 | 182 | 3,185 |
| `words3` | 7 | 10 | 92 | 1,856 |
| `words4` | 8 | 10 | 32 | 968 |
| `words5` | 9 | 10 | 0 | 432 |
| `words6` | 10 | 10 | 0 | 128 |

Every word in `words_j` satisfies $j + 4 \le |w| \le 10$ and letter distance $0 \le c \le 10 + j$ (verified explicitly by both verifiers). Truncating `words0..words4` to length $\le 8$ reproduces Brian Yu's Lean file `UnitDistance/Ihara/Eight/Raw/Data.lean` bit-for-bit (`SHA-256 = 09c60e93b20916a7a07e6a73975fc2b5ed28c03b0b0d2037a3777d8d3dc41567`).

By `UnitDistance.Ihara.Eight.Coordinate.pullback_of_relation` (`Coordinate/Pullback.lean`, replacing `level X 9` with `level X 11` and `d <= 8` with `d <= 10`), any $\{0, 1\}$-supported homogeneous probe $W$ of length $1 \le d \le 10$ over $\{0, \dots, 6\}$ passing `Coordinate.cancel W (folded s j) d` for all $0 \le s < 7$ and $0 \le j < 7$ (49 cyclic translates) defines a linear functional vanishing on `Presentation.ideal R` and `level X (d + 1)`.

## 4. Saturated Degree-10 PBW Frames

### 4.1 86-Slot Degree-10 `Double` PBW Frame

At every terminal companion ($p = 0$), the first-delay ideal contains $U = \operatorname{ideal}(F, 1, z_0) \sqcup \operatorname{ideal}(F, 1, z_1)$. Inside the restricted Lie subalgebra generated from $z_0, z_1$ by squaring (`Masks.sq`, `Symbols.square_direction`) and bracketing (`Masks.comm`, `Symbols.bracket_mem`), we exhibit the exact maximal degree-10 PBW basis of 86 slots with degree multiplicities

$$
(2, 3, 2, 4, 3, 5, 7, 14, 17, 29) \quad \text{at degrees } d = 1, \dots, 10,
$$

yielding

$$
A(t) = (1+t)^2(1+t^2)^3(1+t^3)^2(1+t^4)^4(1+t^5)^3(1+t^6)^5(1+t^7)^7(1+t^8)^{14}(1+t^9)^{17}(1+t^{10})^{29}.
$$

All 86 slots are certified by sparse $\{0, 1\}$-supported probes (maximum probe size 9 words, 203 words total) passing `cancel` against all 49 cyclic translates `folded(s, j)` and yielding the exact $86 \times 86$ identity matrix over $\mathbb{F}_2$.

### 4.2 51-Slot Degree-10 `Side` PBW Frame ($m \le \min(v, 8)$)

In `UnitDistance.Ihara.Eight.Discount` (`Eight/Discount.lean`), `sideWith F z M v` and `discountWith` already hold for arbitrary $M \ge 0$, and `Eight/Kernel.lean` (`kernel_initial`) together with `Eight/Back.lean` (`back_initial`) and `Eight/CompanionBound.lean` already hold for all $m \le v < p \le 9 < 10 \le k$. Setting $M = 8$ uses the 7-periodic residues $(-k) \bmod 7$ for `iter(z, v, m)` ($0 \le m \le 8$, degree $m + 2 \le 10$).

Inside the nested restricted Lie subalgebras generated by $b = z_{v+1}$ and $\operatorname{iter}(z, v, m)$ ($0 \le m \le \min(v, 8)$), we exhibit the exact maximal degree-10 nested PBW basis of 51 slots with cumulative slot counts

$$
\text{counts} = (6, 15, 26, 35, 41, 45, 48, 50, 51) \quad \text{for } v = 0, 1, \dots, 8.
$$

Specifically, extending from degree 8 (`[6, 12, 18, 22, 25, 27, 28]`) to degree 10 adds 23 new slots across degrees 9 and 10 (including 3 new slots at $v = 1$, 5 at $v = 2$, 5 at $v = 3$, 3 at $v = 4$, 2 at $v = 5$, 2 at $v = 6$, 2 at $v = 7$, and 1 at $v = 8$), boosting $H(t, v)$ for every $v \ge 1$. All 51 slots are certified by ultra-sparse probes (maximum probe size 2 words, 67 words total) passing `cancel` on all 49 translates and exact $51 \times 51$ identity pairing over $\mathbb{F}_2$.

At the previous record cut (`[Tir2026-33a-v2]`), these degree-10 frames alone deepen $1 - 3t + 7R$ from $-1.22 \times 10^{-13}$ to $-9.28 \times 10^{-6}$.

## 5. Period-56 Binary Cut Unlocking Bits 17 and 19

With the degree-10 slack, both bit 17 (gap 4 after bit 13) and bit 19 (gap 2 after bit 17) unlock (versus bit 18 in `[Tir2026-33a-v2]`, bit 20 in `[Tir2026-33a]`, and bit 22 in `[SDP2026-33a]`).

Set $t = 481 / 1115$, $p_0 = 9$, and periodic gap sequence

$$
\text{gaps} = [3, 1, 4, 2, 4, 1, 3, 4, 2, 1, 3, 4, 3, 3, 3, 2, 4, 9].
$$

Then:
- Period $P = \sum \text{gaps} = 56$, occupied bits per period $r = 18$, weight shift $P - r = 38$, and $\max(\text{gaps}) = 9 \le 9$ (preserving `hp : p <= 9` and `hk : 10 <= k` verbatim).
- Upper ramification cut

$$
z = \frac{216004955683122604}{72057594037927935} = 2.99767094040674096641\ldots \ge \frac{767}{256}.
$$

- All 159 label entries across two complete periods ($0 \le j < 10 + 2P = 122$) satisfy injectivity, `level == j`, `rawOrder == high_weight`, anchor invariants (`shift >= 11`), companion distance windows (`b < diff * 2^p < 2*b`), coin weights, late conditions, `weight_shift`, `coin_shift`, `distance_shift`, affine growth (`38 j <= 56 * weight + 118`), and the Lemma 3.1 check (`weight >= 11` for every non-`Three.num` label).
- Exact rational evaluation yields

$$
1 - 3t + 7R = -2.54224946978020055\ldots \times 10^{-15} < 0,
$$

certifying

$$
A(2) \ge \frac{10}{7(1 + z)} = \frac{720575940379279350}{2016437848047353773} = 0.35735093004580294665\ldots \quad \square
$$
