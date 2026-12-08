import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# (C1): `|x^ρ| = √x` for a zero `ρ` on the critical line

This is the one certifiable-today piece of the explicit-formula core
(see `../grh-conditional/erdos-985/BACH-DECOMPOSITION.md`, piece (C1), and
`research/FAN-POLLACK-DECOMPOSITION.md`): if every zero of `L(s, χ)` in the
critical strip lies on the line `Re s = 1/2`, then for every such zero `ρ`
and every `x > 0`, `|x^ρ| = √x`. Pure complex arithmetic — the only input
is the zeros-on-the-line statement, taken here as an explicit hypothesis
argument (not an axiom). That hypothesis is a theorem in the
machine-verified Dirichlet-GRH import (`LFunction_eq_zero_re` in
`lsernau/grh-lean`, `grh-compact/src/Main.lean`); it is NOT proved here,
and this file does not depend on the GRH archive — it is reusable by every
lane (770, 985, 695, 462, 820) the day the core lands.
-/

namespace Erdos820

/-- If `L(s, χ)` vanishes only on `Re s = 1/2` in the strip, then
`|x ^ ρ| = √x` for every zero `ρ` in the strip and every `x > 0`. -/
theorem abs_cpow_of_LFunction_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (h : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hzero : DirichletCharacter.LFunction χ ρ = 0) :
    Complex.abs ((x : ℂ) ^ ρ) = Real.sqrt x := by
  have hre : ρ.re = 1 / 2 := h ρ hρ0 hρ1 hzero
  rw [← Complex.norm_eq_abs, Real.norm_cpow_eq_rpow_re_of_pos hx ρ, hre,
    ← Real.sqrt_eq_rpow]

end Erdos820
