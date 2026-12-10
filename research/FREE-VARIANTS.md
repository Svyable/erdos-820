# Free-variant hunt, 820 lane — bridge verdicts + launched work

Date: 2026-12-09/10. Branch: `research/820-free-variants` in `Svyable/erdos-820`.
File launched: `Erdos820/FreeVariants.lean` (wired into `Erdos820.lean` root).

## Target 1 — `erdos_820.variants.erdos_lower` (Erdős [Er74b])

Statement (fc `820.lean`, read firsthand 2026-12-10): `∃ c > 0`, infinitely
often `exp (n ^ (c / (log log n)^2)) < H(n)`. fc tags it `research solved`
but the body is still `sorry`; no Palomar entry.

### Bridge verdict: HOLDS as mathematics; input NOT available in Lean

Our conditional lower bound `exp (n ^ ((log φ − ε) / log log n)) < H(n)`
is strictly stronger than `erdos_lower`, so `erdos_lower` follows from ANY
`ω*` bound of the shape `ω*(n) > n ^ (c / (log log n)^2)` infinitely often
— via the already-proved transfer (`transfer_log`) plus the proved
comparison in `FreeVariants.lean`. Two unconditional inputs exist in the
literature:

1. **Fan–Pollack Thm 1.1 (1.4), unconditional part** (arXiv:2510.14167):
   `ω*(n) > exp (0.6736 · log 2 · log n / log log n)` i.o. — far stronger
   than needed. But its proof replaces GRH with Harman's zero-free-region /
   zero-density machinery: the same explicit-formula core as the GRH route,
   plus more. Not available in Lean.
2. **Erdős's original proof via Prachar (1954)** — read firsthand in
   [Er74b] (Math. Balkanica 4 (1974), 197–202; `users.renyi.hu/~p_erdos/1974-27.pdf`,
   §II, pp. 200–201): "For infinitely many `n`, `n` has more than
   `exp (c₂ log n / (log log n)²)` divisors of the form `p − 1`"
   (K. Prachar, *Über die Anzahl der Teiler einer natürlichen Zahl welche
   die Form p−1 haben*, Monatshefte für Math. 59 (1954), 91–97), i.e.
   `ω*(n) > n ^ (c / (log log n)^2)`. Erdős then argues: if
   `p₁,…,p_s` are the primes with `p−1 ∣ n` and `(k^n−1, l^n−1) = 1`,
   each `pᵢ ∣ k·l`, so `k·l ≥ ∏ pᵢ > exp ((1−o(1)) s log s)` by PNT, hence
   `H(n)` is large. Prachar's proof is Brun-sieve + PNT; Mathlib has
   neither a Brun sieve nor the needed shifted-prime estimates.

So: **GRH is NOT load-bearing for `erdos_lower` in principle** (unconditional
proofs exist), but **in Lean practice the replacement inputs are both major
analytic formalizations** — the GRH route is not shortcut this way. Pivot
to target 2 for the shipped reduction; target 1 ships as a proved reduction.

### What is proved (in `FreeVariants.lean`)

- `tendsto_log_div_log_log_sq_atTop` (+ nat version): `log x / (log log x)^2 → ∞`.
- `eventually_rpow_comparison`: eventually
  `n ^ ((c/2)/(log log n)^2) < (log 2/2) · n ^ (c/(log log n)^2)`.
- `erdos_lower_of_prachar`: Prachar's `ω*` bound (as a hypothesis) implies
  `erdos_lower` (exact fc statement, constant halved to absorb the transfer
  factor). Note: Erdős used PNT for `∏ p > exp((1−o(1)) s log s)`; the
  trivial `∏ p ≥ 2^s` already suffices, so **no PNT is used** in the reduction.
- Remaining gap for target 1: formalize Prachar's theorem (or Fan–Pollack
  (1.4)) in Lean. That is a standalone analytic project (sieve + PNT-level
  shifted-prime counting), not a one-session job.

## Target 2 — upper half of `log_log_exponent`

Statement (fc `820.lean`): `∃ c > 0, ∀ ε > 0`, eventually
`H(n) < exp (n ^ ((c+ε)/log log n))`.

### Bridge verdict: CONFIRMED — one-line reduction, proved

Mira Leung's `two_pow_upper` (PALOMAR-2026-12-08-000072, repo
`miraleung/formal-conjectures-proofs`, `erdos-820-two-pow-upper`,
commit `1c0bc1e398939d7f6bb512efbb0c844a60a33041` per the variant matrix;
read firsthand) proves, with `c = log 2`, that eventually
`K(n) < exp (n ^ ((log 2 + ε)/log log n))`, via
`K(n) ≤ exp (50 τ(n) (log n)^2)` for `n ≥ 16` plus a Wigert-type divisor
bound (`Proof.lean`, 1546 lines, 0 sorry — grep confirms no `sorry`/`admit`
in her `Solution.lean` or `Erdos820TwoPowUpper/*.lean`).

The bridge is `H(n) ≤ K(n)` for `n ≥ 2`: the pair `(k, l) = (2, K(n))`
witnesses `H(n)`, since `K(n) ≥ 3` (`k = 2` never works for `n ≥ 2`) and
`gcd (2^n−1, K(n)^n−1) = 1` is `K`'s defining coprimality. Hence Mira's
bound implies the `H(n)` upper half with the **same** constant `c = log 2`.

### What is proved (in `FreeVariants.lean`)

- `K` (copied from fc `820.lean`, Apache-2.0), `K_spec` (attainment for `n ≥ 2`),
  `three_le_K` (`K(n) ≥ 3` for `n ≥ 2`), `H_le_K` (`H(n) ≤ K(n)` for `n ≥ 2`).
- `upper_half_of_two_pow_upper`: Mira's theorem (as a hypothesis) implies
  the `H(n)` upper half with the same `c`.
- Remaining gap for target 2: formalize Mira's `K`-bound in this repo
  (port her 1546-line `Proof.lean`: Bonferroni/sieve counting over
  `ZMod` residue classes + divisor asymptotics — self-contained, no
  L-functions, the most portable analytic input in the 820 portfolio),
  or add her repo as a dependency. Either way the reduction above is the
  exact interface: discharge `hK` and the upper half is proved.

### What this does NOT do

`log_log_exponent` as a whole needs ONE constant `c` for both halves. The
lower half is known with `c = log φ` (conditional on Fan–Pollack GRH) and
the upper half with `c = log 2` (conditional on Mira's theorem). Since
`log φ < log 2`, no single `c` is established by combining them; the full
variant stays open. The two halves are now each reduced to exactly one
named analytic input.

## Verification status

- **CI GREEN** — PR #1, run **48448754791** (Dec 10, 01:31 UTC): `lake build
  Solution Erdos820` + sorry audit pass (2m11s). This also fixed two
  pre-existing blockers: (a) `Solution.lean` could not even build on `main`
  (last 3 main runs red) because module files imported non-module
  `Transfer`/`Absorption` — fixed with `module` headers + `@[expose]
  public section` + `public import`s; (b) the `Solution.lean` assembly
  itself had a wrong `obtain` nesting (and-eventually nests left) — fixed,
  so `golden_ratio_lower_of_fan_pollack` now elaborates for the first time.
- **Axiom audit (firsthand, from the CI log):** all nine new theorems
  (`H_spec`, `K_spec`, `three_le_K`, `H_le_K`,
  `upper_half_of_two_pow_upper`, `tendsto_log_div_log_log_sq_atTop`,
  `tendsto_log_div_log_log_sq_nat`, `eventually_rpow_comparison`,
  `erdos_lower_of_prachar`) depend on axioms
  `[propext, Classical.choice, Quot.sound]` only — no `sorryAx`.
  `#print axioms` lines are in `FreeVariants.lean` so CI prints this every run.
- The only `declaration uses 'sorry'` warnings are the two pre-existing ones
  in `Challenge.lean` (`fan_pollack_grh`, `erdos_820_golden_ratio_lower`);
  the new file has 0 sorry and does not depend on them.
- `Solution.lean`'s `golden_ratio_lower_of_fan_pollack` assembly is
  untouched in content by this branch except for the `hfreq` nesting fix;
  its elaboration is now verified by CI (it builds).
- Nothing in this branch is submitted to Palomar; both new theorems are
  conditional reductions (hypotheses as arguments), per the publication gate.
