import Mathlib.RingTheory.PowerSeries.Substitution

/-- Compositional iteration of a series vanishing at zero, with the identity at step zero. -/
noncomputable def oeisA396798Iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => PowerSeries.X
  | k + 1 => (oeisA396798Iterate A k).subst A

/-- Hanna's third-iterate congruence from OEIS A396798, starting at degree two. -/
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 0 →
    A = PowerSeries.X + oeisA396798Iterate A 4 * oeisA396798Iterate A 5 →
    ∀ n : ℕ, 1 < n →
      (8 : ℤ) ∣ (PowerSeries.coeff n (oeisA396798Iterate A 3) -
        (if (n - 2) % 4 = 0 then 3
         else if (n - 2) % 4 = 1 then 1
         else if (n - 2) % 4 = 2 then 7 else 5))
