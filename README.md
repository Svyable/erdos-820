# Erdős 820: unconditional golden-ratio lower bound `c_H ≥ log φ`

**Status (Dec 8, 2026): transfer PROVED in Lean; absorption PROVED in Lean;
assembly WRITTEN from those pieces (elaboration pending a quiet cell);
analytic input (Fan–Pollack Thm 1.1) open. Do not present `c_H ≥ log φ`
as proved.**

## The claim (N1)

`log H(n) > (log φ + o(1)) · log n / log log n` for infinitely many `n`,
i.e. `c_H ≥ log φ = 0.4812…` — upgrading the best unconditional constant
(`0.6736 · log 2 ≈ 0.4669`) to the golden ratio. Lower half of
`Erdos820.erdos_820.variants.log_log_exponent` with `c = log φ`.
The upper half (`c_H ≤ log 2`) is NOT covered.

## Why it is (apparently) novel

- Fan & Pollack, *The maximal order of the shifted-prime divisor function*,
  arXiv:2510.14167v1, Thm 1.1 (refereed: *Integers* 26A (2026), #A9):
  `ω*(n) > exp((log φ + o(1)) · log n / log log n)` infinitely often,
  **under GRH for Dirichlet L-functions** — verified firsthand from the
  arXiv abstract (15 Oct 2025) and the erdosproblems.ai claim page
  (read 2026-12-08). The hypothesis enters only through primes in
  progressions mod `d ≤ x^(1/2)/(log x)^3` — Dirichlet `L`-functions only,
  nothing stronger (no Dedekind/Hecke/automorphic).
- Alpöge's machine-verified Dirichlet GRH (Nov 20 archive, certified
  Nov 21 by Lean FRO + Mathlib Initiative; `lsernau/grh-lean`,
  `LFunction_ne_zero_of_half_lt_re`, zero sorry in `src/`) discharges
  exactly that hypothesis.
- The transfer `log H(n) > ω*(n)` is elementary — **proved here**
  (`Erdos820/Transfer.lean`, exit 0, axiom-clean; see
  `research/TRANSFER.md`). Van Doorn's erdosproblems.com comment
  (17 July 2026) applied the same argument only to Fan–Pollack's
  unconditional constant and never mentions GRH.
- First statement of the combination, as far as the erdosproblems.ai
  card's Nov 25, 2026 search found: Manan Gupta's erdos-notes note
  (23 Nov 2026, AI-assisted, unrefereed). Live re-check 2026-12-08
  (arXiv + erdosproblems.com/820 + web search) found no earlier or newer
  statement of the unconditional bound, and no unconditional `c_H ≥ log φ`
  anywhere. The only 820 proof claim is Price's (July 2026) — the UPPER
  bound `H(n) < exp(n^((log 2 + ε)/log log n))`, unrefereed, not used here.
- Caveat: the Nov 25 search did not cover MathSciNet, zbMATH, books, or
  the survey literature. Treat novelty as "appears new" until a human
  literature check confirms it.

## What is done

- **`Erdos820/Transfer.lean` — PROVED, Lean-checked on this cell**
  (`lake env lean` via the erdos-514 project's prebuilt Mathlib oleans,
  exit 0, no errors/warnings; re-verified Dec 8, exit 0). Five theorems,
  zero sorry, all axiom-clean (`[propext, Classical.choice, Quot.sound]`):
  `dvd_pow_sub_one_of_prime` (Fermat, divisibility form),
  `prime_dvd_mul_of_coprime`, `transfer` (`2 ^ ω*(n) ≤ k * l`),
  `transfer_sq`, `transfer_log` (`ω*(n) * log 2 < 2 * log l`).
  Key point: the trivial bound `∏ p ≥ 2 ^ m` suffices — no PNT needed,
  because the `o(1)` slack absorbs the constant factor.
- **`Erdos820/Absorption.lean` — PROVED Dec 8** (`lake env lean`, exit 0,
  8.6s, no errors; axioms `[propext, Classical.choice, Quot.sound]`).
  Four theorems, zero sorry: `tendsto_log_div_log_log_atTop`
  (`log x / log log x → ∞`, from `log =o (·^(1/2))`),
  `tendsto_rpow_div_log_log_atTop`, `eventually_absorption`,
  `eventually_absorption_nat`. Pure real analysis — no GRH, no number
  theory. This closes the `Solution.lean` sorry: the constant factor
  `log 2 / 2` is absorbed by the `o(1)` slack.
- **`Solution.lean` — assembly WRITTEN, elaboration pending.**
  `golden_ratio_lower_of_fan_pollack` is written with no sorry from
  `transfer_log` + `eventually_absorption_nat` + `H_spec` (transplanted
  verbatim from fc `820.lean`, proved there). Its elaboration is NOT yet
  verified: the olean-chain check (Transfer → Absorption → Challenge →
  Solution) was started Dec 8 and starved — `Transfer.olean` built
  (exit 0), the Absorption compile stalled at cell load ~8 (other
  burners' Lean jobs). Re-run on a quiet cell; the resume command is in
  `research/FAN-POLLACK-DECOMPOSITION.md`'s status section. Do not treat
  the assembly as checked until then.
- **`Erdos820/ZeroModulus.lean` — (C1) WRITTEN, check pending.**
  `abs_cpow_of_LFunction_zero`: if every zero of `L(s, χ)` in the strip
  lies on `Re s = 1/2`, then `|x^ρ| = √x`. The Lean check was started
  Dec 8 and killed at cell load ~8; re-run on a quiet cell.
- **Fan–Pollack decomposition** (`research/FAN-POLLACK-DECOMPOSITION.md`):
  the paper's GRH proof read firsthand (arXiv HTML v1, §§1–3); the single
  analytic input is (4.1) `π(x; d, 1) ≫ x/(φ(d) log x)`, everything else
  is elementary counting (FP-COUNT, FP-D with the entropy computation
  giving `log φ`, FP-ASSEMBLY). The explicit-formula core (A)+(B) is the
  entire remaining gap — and the same core blocks 770/985/695/462.
- **Scaffold**: `Challenge.lean` (statement + `fan_pollack_grh`
  hypothesis), `lakefile.toml`, `lean-toolchain` v4.35.0-rc2,
  `formalization.yaml` draft (sorry_count now 2 — Challenge only).

## What remains

1. **Verify the assembly on a quiet cell** — re-run the olean chain
   (Transfer → Absorption → Challenge → Solution); then `sorry_count`
   is 2 and 820 is reduced to exactly one hypothesis, `fan_pollack_grh`.
2. **Formalize Fan–Pollack Thm 1.1** — the missing analytic input:
   the explicit-formula core (A) Perron + (B) zero counting, then (C)
   the zero-sum estimate giving (4.1), then FP-COUNT/FP-D/FP-ASSEMBLY.
   Multi-thousand lines; the same core that blocks 770/985/695/462.
   This is the real work.
3. **Human literature check** (MathSciNet/zbMATH) before claiming
   priority in print.
4. **Submit** (Palomar entry + fc PR) — needs Sven's per-item tap.
   No `Svyable/erdos-820` repo exists yet — the parent handles repo
   creation; do not create it from a burner.

## Honesty

"Unconditional" means conditional only on the machine-verified
Dirichlet-GRH import. No human has read Alpöge's argument end-to-end;
Clay still lists RH unsolved. The Fan–Pollack full text (PDF) was not
read firsthand — the theorem statement was verified via the arXiv abstract
and the erdosproblems.ai library page for Thm 1.1; the hypothesis scope
(Dirichlet only, via primes in progressions) is stated explicitly there.

## Files

- `Erdos820/Transfer.lean` — proved transfer (exit 0, axiom-clean)
- `Challenge.lean`, `Solution.lean` — Palomar-style skeletons (sorry-marked)
- `research/TRANSFER.md` — full paper proof of the transfer
- `lakefile.toml`, `lean-toolchain`, `formalization.yaml`
