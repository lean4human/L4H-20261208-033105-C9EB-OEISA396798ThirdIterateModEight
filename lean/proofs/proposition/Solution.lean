-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveThirdModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)

private theorem a396798_iterate_eq (A : PowerSeries ℤ) (k : ℕ) :
    oeisA396798Iterate A k = iterate A k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [oeisA396798Iterate, iterate, ih]

-- Degree contraction lemmas adapted from TrureTuring (Apache-2.0).
-- D5/S1/Recurrence/Invariants/ThreeFourIterateProductModSix.lean
variable {R : Type*} [CommRing R]

private theorem coeff_eq_of_dvd {f g : PowerSeries R} {d n : ℕ}
    (h : (X : PowerSeries R) ^ d ∣ f - g) (hn : n < d) : coeff n f = coeff n g := by
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp h n hn

private theorem subst_congr {f g u v : PowerSeries R} {d : ℕ}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hf : (X : PowerSeries R) ^ d ∣ f - g)
    (huv : (X : PowerSeries R) ^ d ∣ u - v) :
    (X : PowerSeries R) ^ d ∣ f.subst u - g.subst v := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  simp only [map_sub, sub_eq_zero]
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro k
  by_cases hk : k < d
  · rw [coeff_eq_of_dvd hf hk,
      coeff_eq_of_dvd (huv.trans (sub_dvd_pow_sub_pow u v k)) hn]
  · have vanishes (w : PowerSeries R) (hw : constantCoeff w = 0) :
        coeff n (w ^ k) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hw) k) n (by omega)
    rw [vanishes u hu, vanishes v hv, smul_zero, smul_zero]

private theorem iterate_constant (f : PowerSeries R) (h : constantCoeff f = 0) (k : ℕ) :
    constantCoeff (iterate f k) = 0 := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => exact constantCoeff_subst_eq_zero h _ ih

private theorem iterate_congr {f g : PowerSeries R} {d : ℕ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : (X : PowerSeries R) ^ d ∣ f - g) (k : ℕ) :
    (X : PowerSeries R) ^ d ∣ iterate f k - iterate g k := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => exact subst_congr hf hg ih h

-- Each factor vanishes at zero, so the product gains one degree of agreement.
private theorem product_contract {f g : PowerSeries R} {d : ℕ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : (X : PowerSeries R) ^ d ∣ f - g) (p q : ℕ) :
    (X : PowerSeries R) ^ (d + 1) ∣
      (X + iterate f p * iterate f q) - (X + iterate g p * iterate g q) := by
  have hp := mul_dvd_mul (iterate_congr hf hg h p)
    (X_dvd_iff.mpr (iterate_constant f hf q))
  have hq := mul_dvd_mul (iterate_congr hf hg h q)
    (X_dvd_iff.mpr (iterate_constant g hg p))
  rw [← pow_succ] at hp hq
  convert dvd_add hp hq using 1
  ring

private theorem a396798_source_eq (A : PowerSeries ℤ) (hzero : constantCoeff A = 0)
    (heq : A = X + iterate A 4 * iterate A 5) : A = generatingSeries := by
  let step : PowerSeries ℤ → PowerSeries ℤ := fun f => X + iterate f 4 * iterate f 5
  let approx : ℕ → PowerSeries ℤ := fun d => step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      simp [step, iterate_constant _ ih]
  have agrees (d : ℕ) : (X : PowerSeries ℤ) ^ d ∣ A - approx d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [approx_succ]
      change (X : PowerSeries ℤ) ^ (d + 1) ∣ A - (X + iterate (approx d) 4 * iterate (approx d) 5)
      simpa only [← heq] using product_contract hzero (approx_zero d) ih 4 5
  ext n
  rw [generatingSeries, coeff_mk]
  exact coeff_eq_of_dvd (agrees (n + 1)) (Nat.lt_succ_self n)

theorem wishpool_solution : wishpool_target_prop := by
  intro A hzero heq n hn
  have hsource : A = generatingSeries :=
    a396798_source_eq A hzero (by simpa only [a396798_iterate_eq] using heq)
  simpa only [a396798_iterate_eq, hsource] using
    D5.S1.Recurrence.Residue.IterateProductFourFiveThirdModEight.result n hn
