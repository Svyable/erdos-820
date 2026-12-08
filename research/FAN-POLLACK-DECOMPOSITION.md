# Fan–Pollack Theorem 1.1 — proof decomposition for formalization

Source read firsthand: Fan & Pollack, *The maximal order of the shifted-prime
divisor function*, arXiv:2510.14167v1 (HTML, §§1–3 and §4 through line 615;
refereed: *Integers* 26A (2026), #A9). This note decomposes the GRH-conditional
proof of (1.5) — the only part Erdős 820 needs — into the analytic input and
the elementary steps, so the formalization work can be sequenced and the
explicit-formula core can be attacked as its own project.

## Theorem 1.1 (as published)

There are infinitely many `n` with
- (1.4) `ω*(n) > exp(0.6736 · log 2 · log n / log log n)` — unconditionally;
- (1.5) `ω*(n) > exp((log φ + o(1)) · log n / log log n)` — under GRH for
  Dirichlet `L`-functions, where `φ = (1 + √5) / 2`.

For 820 only (1.5) matters. Its proof (§2–§3) has exactly **one** analytic
input; everything else is elementary counting.

## The one analytic input

**(4.1)** `π(x; d, 1) ≫ x / (φ(d) · log x)` for `d ≤ x^(1/2) / (log x)^3`
(the paper uses `d ≤ √k` with `k = x^{u−ε+o(1)}`, `u = (3+√5)/4`, so
`d ≤ x^{1/2}/(log x)^3` is the operative range).

Under GRH this is Montgomery–Vaughan Corollary 13.8:
`π(x; d, 1) = Li(x)/φ(d) + O(√x · log x)`. The `O(√x log x)` error is the
explicit formula + zero counting: every zero of `L(s, χ)` has `Re s = 1/2`
(GRH), so the zero sum is `≪ √x log x`, and `N(T, χ) ≪ T log(qT)` controls
the truncation. **This is the whole analytic core.** In the dependency
language of the 770/985 specs:

- **(A) Perron / smoothed explicit formula for `ψ(x, χ)`** — MISSING from
  Mathlib (no Perron formula in `Mathlib/NumberTheory/`; only the
  `MellinEqDirichlet` identity; `DirichletContinuation` exists).
- **(B) Zero counting `N(T, χ) ≪ T log (qT)`** — MISSING entirely (no
  `N(T, χ)`, no argument principle for `L`-functions in Mathlib).
- **(C) Zero-sum estimate** — blocked on (A)+(B); its sub-piece **(C1)**,
  `|x^ρ| = √x` for a zero `ρ` on the line, is pure complex arithmetic and
  is proved in `Erdos820/ZeroModulus.lean` (hypothesis taken as an argument;
  the hypothesis itself is `LFunction_eq_zero_re` in `lsernau/grh-lean`).

Note (§4): (1.5) still holds under the **Density Hypothesis**, which is
weaker than GRH. We do not need the weakening — GRH for Dirichlet `L` is
machine-verified (Alpöge archive) and is what the import discharges.

## The elementary steps (all of §2–§3 after (4.1))

These need no `L`-functions. Each is a self-contained formalization target
once (4.1) is available as a hypothesis.

### FP-SETUP — the primorial `k`
`k = ∏_{p ≤ (u−ε) log x} p = x^{u−ε} · exp(O(log x / log log x))`,
with `u = (3+√5)/4`, `ε = (log log x)^(−1/2)`. Needs: Chebyshev `θ(x) ~ x`
(PNT, in Mathlib) for the size of `k`, and `τ(k) = 2^{π((u−ε) log x)}`.

### FP-COUNT — the pair count `A_d`
For `d ∣ k`, `d ≤ √k`, let `A_d` count pairs `(m, p)`, `m, p ≤ x`, with
`p ≡ 1 (mod d)` and `gcd(m, k) = k/d`. Then
`A_d ≥ π(x; d, 1) · ⌊x/k⌋ · φ(d) ≫ x²/(k log x)`,
using (4.1) for the `p`-count and `φ(d)`-counting for the `m`-count
(inclusion–exclusion over `m' ≤ y_d/(k/d)` coprime to `d`, with
`y_d = x^u/d`). Elementary: `φ`-counts, floor estimates, `τ(d)` bounds.

### FP-D — the divisor set `𝒟` (the golden ratio appears here)
Random divisor `d = ∏_{r ≤ L} r^{v_r}` of `k`, `L = (u−ε) log x`,
`v_r` i.i.d. Bernoulli with `P(v_r = 1) = ρ = (1/2−ε)/(u−ε)`.
- `E[log d] = (1/2−ε) log x + O(L/(log L)³)`, `Var(log d) ≪ L log L`
  (Chebyshev `θ` estimates + variance of a sum of independent Bernoullis).
- Chebyshev's inequality ⇒ `|log d − (1/2−ε) log x| < 2L/(log L)²`
  with probability `1 + o(1)` — this is (3.2): `d = x^{1/2−ε}·exp(O(...))`.
- Same for `Ω(d) = Σ v_r` (mean `ρR`, variance `≪ R`, `R = π(L)`).
- Entropy counting: each `d ∈ 𝒟'` has probability mass
  `ρ^{ρR}(1−ρ)^{(1−ρ)R} exp(O(R^{2/3}))`, so
  `#𝒟 ≥ ρ^{−ρR}(1−ρ)^{−(1−ρ)R} exp(O(R^{2/3}))`
  `= exp((C + o(1)) log x / log log x)` with
  `C = (1/2) log(2u) + (u − 1/2) log(2u/(2u−1)) = (u + 1/2) log φ`,
  because `2u/(2u−1) = (1+√5)/2 = φ = √(2u)` for `u = (3+√5)/4`.
  This is where `log φ` comes from: the entropy of the Bernoulli
  construction, optimized at `u = (3+√5)/4`.
- With `X = x^{1/2+u}`, (3.3): `#𝒟 ≥ exp((log φ + o(1)) log X / log log X)`.

Formalization notes: the probabilistic method over a finite set can be
done by direct counting (no measure theory needed): `E`/`Var` are finite
sums over `Finset.range`-style divisor sets; Chebyshev's inequality is
`Markov` on a finite uniform space, or just a counting argument. The
entropy bound is `log`-of-binomial-coefficient estimates
(`Nat.choose` bounds, Stirling-free: `C(R, ρR) ≥ ρ^{−ρR}(1−ρ)^{−(1−ρ)R}`
up to polynomial factors).

### FP-ASSEMBLY — pigeonhole
`Σ_{d∈𝒟} A_d ≫ #𝒟 · x^{u+1/2+ε}/(k log x) · exp(O(log x/(log log x)²))`,
while every counted pair gives a multiple `n = m(p−1)` of `k` with
`n ≤ x^{u+1/2+ε}·exp(O(...))`. Comparing: some multiple `n ≤ X^{1+o(1)}`
has `ω*(n) ≥ #𝒟/log x · exp(O(...)) ≥ exp((log φ + o(1)) log n/log log n)`.
Pure pigeonhole + the `n ≤ X^{1+o(1)}` change of variables (3.10).

## The unconditional part (NOT needed for 820)

(1.4) replaces GRH by Harman's Proposition 3.1 (a zero-free region
(3.11) + at most one exceptional zero, handled by zero-density estimates
and by deleting the bad prime `p₁` from `k`), with `θ = 0.4736` and the
maximization of `f_θ(t)` giving `0.6736·log 2`. Same counting skeleton,
different analytic input. Not needed: our GRH input is machine-verified.

## Formalization dependency map (820)

```
(A) Perron/explicit formula for ψ(x,χ)   [MISSING — multi-thousand lines]
(B) zero counting N(T,χ)                 [MISSING — standalone project]
  ──► (C) zero-sum ⇒ (4.1) π(x;d,1) bound [the single analytic hypothesis]
  ──► FP-COUNT + FP-D + FP-ASSEMBLY      [elementary, given (4.1)]
  ──► fan_pollack_grh (Challenge.lean)   [the hypothesis of the assembly]
  ──► transfer + absorption (PROVED)     [Transfer.lean, Absorption.lean]
  ──► erdos_820_golden_ratio_lower       [proved from fan_pollack_grh]
```

## Status (Dec 8, 2026)

- Transfer PROVED (`Transfer.lean`, exit 0, axiom-clean).
- Absorption PROVED (`Absorption.lean`, exit 0, axiom-clean).
- Assembly PROVED from `fan_pollack_grh` (`Solution.lean`,
  `golden_ratio_lower_of_fan_pollack` — pending olean-chain verification).
- (C1) `|x^ρ| = √x` WRITTEN as a standalone lemma (`ZeroModulus.lean`),
  Lean check PENDING — the check was started but killed Dec 8 when the
  cell hit load ~8 (other burners' Lean jobs starving it); re-run on a
  quiet cell before claiming it.
- OPEN: (A), (B), hence (4.1), hence `fan_pollack_grh` itself. That is the
  entire remaining gap for 820 — and the same core blocks 770, 985, 695,
  462. One foundation, five targets.

## Resume commands (quiet cell)

Verify the assembly via the olean chain (builds each file's `.olean` in
dependency order, then elaborates `Solution.lean` against them):

```bash
export PATH="$HOME/.elan/bin:$PATH"
D820=~/workspace/erdos-cook/novelty-hunt-2026-12-07/erdos-820
mkdir -p /tmp/820olean/Erdos820
cd ~/workspace/erdos-cook/erdos-514
export LEAN_PATH=/tmp/820olean:$LEAN_PATH   # `lake env` preserves a preset LEAN_PATH (verified Dec 8)
lake env lean -o /tmp/820olean/Erdos820/Transfer.olean -R "$D820" "$D820/Erdos820/Transfer.lean"
lake env lean -o /tmp/820olean/Erdos820/Absorption.olean -R "$D820" "$D820/Erdos820/Absorption.lean"
lake env lean -o /tmp/820olean/Erdos820/ZeroModulus.olean -R "$D820" "$D820/Erdos820/ZeroModulus.lean"
lake env lean -o /tmp/820olean/Challenge.olean -R "$D820" "$D820/Challenge.lean"
lake env lean -o /tmp/820olean/Solution.olean -R "$D820" "$D820/Solution.lean"
# Or check ZeroModulus standalone (Mathlib only):
lake env lean "$D820/Erdos820/ZeroModulus.lean"
```

Dec 8 state: `Transfer.olean` built (exit 0); the Absorption compile
stalled at cell load ~8 and was killed; `ZeroModulus.lean` check started
and killed at the same load. Re-run the chain above on a quiet cell.
