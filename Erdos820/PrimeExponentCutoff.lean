import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Primorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

namespace Erdos820.PrimeExponent

open Filter

/-- The nontrivial prime factors at a prime exponent lie in the progression 1 mod p. -/
theorem exponent_dvd_sub_one {a p q : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hpow : q ∣ a ^ p - 1) (hbase : ¬ q ∣ a - 1) : p ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpowz : (a : ZMod q) ^ p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hpow
    rw [Nat.cast_sub (Nat.one_le_pow p a ha), Nat.cast_pow, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hbasez : (a : ZMod q) ≠ 1 := by
    intro h
    apply hbase
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub ha, Nat.cast_one, h, sub_self]
  have hne : (a : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hpowz
    exact zero_ne_one hpowz
  have hord : orderOf (a : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hpowz) with h | h
    · exact False.elim (hbasez (orderOf_eq_one_iff.mp h))
    · exact h
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

/-- A covered interval following an invertible anchor raises the same cutoff.
The modular inverse transports a Jacobsthal gap to the multiplier axis. -/
theorem cutoff_of_covered_gap {C R M m a p q : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hq : q.Prime) (hR : R < p) (hinv : p * m ≡ 1 [MOD M])
    (cover : ∀ k : ℕ, 1 ≤ k → k ≤ C → ∃ r : ℕ, r.Prime ∧ r ≤ R ∧ r ∣ M ∧ r ∣ m + k)
    (hpow : q ∣ a ^ p - 1) (hbase : ¬ q ∣ a - 1) : C * p + 1 < q := by
  obtain ⟨k, hk⟩ := exponent_dvd_sub_one ha hp hq hpow hbase
  have hq2 := hq.two_le
  have eq_q : q = p * k + 1 := by omega
  by_contra! h
  have hkC : k ≤ C := by
    by_contra! hlt
    have hmul := Nat.mul_lt_mul_of_pos_left hlt hp.pos
    rw [Nat.mul_comm p C] at hmul
    omega
  have hkpos : 1 ≤ k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    simp at eq_q
    omega
  obtain ⟨r, hr, hrR, hrM, hrmk⟩ := cover k hkpos hkC
  have hrq : r ∣ q := by
    have h0 := Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left hrmk p)
    have h1 := (hinv.of_dvd hrM).add (Nat.ModEq.refl (p * k))
    rw [← Nat.mul_add, add_comm 1, ← eq_q] at h1
    exact Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0)
  have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
  have hqp : p < q := by
    have hkp := Nat.mul_le_mul_left p hkpos
    simp only [mul_one] at hkp
    omega
  omega

/-- Choosing an exponent 1 modulo the primorial excludes every nontrivial prime
factor at or below the specified multiple of that exponent, simultaneously in every base. -/
theorem cutoff {C a p q : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hsmall : C + 1 < p) (hmod : p ≡ 1 [MOD primorial (C + 1)])
    (hpow : q ∣ a ^ p - 1) (hbase : ¬ q ∣ a - 1) : C * p + 1 < q := by
  refine cutoff_of_covered_gap (M := primorial (C + 1)) (m := 1) ha hp hq hsmall ?_ ?_ hpow hbase
  · simpa using hmod
  · intro k hk hkC
    let r := (k + 1).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrk : r ∣ k + 1 := Nat.minFac_dvd _
    have hrle : r ≤ k + 1 := Nat.le_of_dvd (by omega) hrk
    exact ⟨r, hr, by omega, hr.dvd_primorial_iff.mpr (by omega), by simpa [Nat.add_comm] using hrk⟩

/-- A bounded-prime cover after a coprime anchor supplies arbitrarily large
prime exponents for the transferred cutoff, via Dirichlet. -/
theorem frequently_cutoff_of_covered_gap {C R M m : ℕ} (hM : M ≠ 0) (hc : m.Coprime M)
    (cover : ∀ k : ℕ, 1 ≤ k → k ≤ C → ∃ r : ℕ, r.Prime ∧ r ≤ R ∧ r ∣ M ∧ r ∣ m + k) :
    ∃ᶠ p : ℕ in atTop, p.Prime ∧
      ∀ a q : ℕ, 1 ≤ a → q.Prime → q ∣ a ^ p - 1 → ¬ q ∣ a - 1 → C * p + 1 < q := by
  let b := ((m : ZMod M)⁻¹).val
  have hbm : b * m ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [b] using ZMod.val_inv_mul hc
  have hb : b.Coprime M := Nat.coprime_of_mul_modEq_one m hbm
  rw [frequently_atTop]
  intro B
  obtain ⟨p, hp, hpP, hpb⟩ := Nat.forall_exists_prime_gt_and_modEq (max B R) hM hb
  have hinv := (hpb.mul (Nat.ModEq.refl m)).trans hbm
  exact ⟨p, by omega, hpP, fun _ _ ha hq hpow hbase =>
    cutoff_of_covered_gap ha hpP hq (by omega) hinv cover hpow hbase⟩

/-- Arbitrarily large prime exponents exclude all bounded-multiplier nontrivial
prime factors in every positive base. -/
theorem frequently_prime_cutoff (C : ℕ) :
    ∃ᶠ p : ℕ in atTop, p.Prime ∧
      ∀ a q : ℕ, 1 ≤ a → q.Prime → q ∣ a ^ p - 1 → ¬ q ∣ a - 1 → C * p + 1 < q := by
  rw [frequently_atTop]
  intro m
  obtain ⟨p, hp, hpP, hpM⟩ := Nat.forall_exists_prime_gt_and_modEq (max m (C + 1))
    (primorial_ne_zero (C + 1)) (Nat.coprime_one_left (primorial (C + 1)))
  exact ⟨p, by omega, hpP, fun _ _ ha hq hpow hbase => cutoff ha hpP hq (by omega) hpM hpow hbase⟩

/-- In particular, every common prime witness to badness in Erdős #820
must lie beyond the cutoff on this infinite prime subsequence. -/
theorem frequently_erdos820_no_small_witness (C : ℕ) :
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ ∀ q : ℕ, q.Prime →
      q ∣ 2 ^ p - 1 → q ∣ 3 ^ p - 1 → C * p + 1 < q :=
  (frequently_prime_cutoff C).mono fun _ ⟨hp, h⟩ =>
    ⟨hp, fun q hq h2 _ => h 2 q (by omega) hq h2 (by simpa using hq.ne_one)⟩

set_option maxRecDepth 20000 in
/-- A positive finite control with nontrivial inverse: the gap after 113 in
the 11-primorial wheel has 13 covered successors. -/
theorem cutoff_3557 {a q : ℕ} (ha : 1 ≤ a) (hq : q.Prime)
    (hpow : q ∣ a ^ 3557 - 1) (hbase : ¬ q ∣ a - 1) : 46242 < q := by
  refine cutoff_of_covered_gap (C := 13) (R := 11) (M := 2310) (m := 113)
    ha (by decide) hq (by decide) (by decide) ?_ hpow hbase
  intro k hk hk'
  interval_cases k <;> first
  | exact ⟨2, by decide⟩
  | exact ⟨3, by decide⟩
  | exact ⟨5, by decide⟩
  | exact ⟨7, by decide⟩
  | exact ⟨11, by decide⟩

set_option maxRecDepth 10000 in
/-- Negative control: even on an excluded initial multiplier range, a later
common prime may exist. 43 is 1 mod 6, but its multiplier-10 witness is 431. -/
theorem cutoff_does_not_imply_good :
    (43 : ℕ).Prime ∧ 43 ≡ 1 [MOD 6] ∧ (431 : ℕ).Prime ∧ 431 ∣ 2 ^ 43 - 1 ∧ 431 ∣ 3 ^ 43 - 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    rw [Nat.dvd_iff_mod_eq_zero] <;> norm_num

#print axioms cutoff_3557
#print axioms cutoff_does_not_imply_good
#print axioms cutoff_of_covered_gap
#print axioms cutoff
#print axioms frequently_cutoff_of_covered_gap
#print axioms frequently_prime_cutoff
#print axioms frequently_erdos820_no_small_witness

end Erdos820.PrimeExponent
