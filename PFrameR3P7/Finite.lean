module

public import PFrameR3P7.Sphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Energy of finitely supported measures
-/

@[expose] public section

open MeasureTheory

namespace PFrameR3P7

variable {ι : Type*} [Fintype ι]

/-- the probability measure with mass `w i` at `x i` -/
noncomputable def atomicMeasure (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (x : ι → Sp3) : ProbabilityMeasure (Sp3) :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i), ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hs, ENNReal.ofReal_one]⟩⟩

theorem integral_atomic (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (x : ι → Sp3)
    (f : Sp3 → ℝ) :
    ∫ y, f y ∂(atomicMeasure w hw hs x : Measure (Sp3)) = ∑ i, w i * f (x i) := by
  change ∫ y, f y ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) = _
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

theorem energy_atomic (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (x : ι → Sp3) :
    pFrameEnergy3 7 (atomicMeasure w hw hs x) = ∑ i, ∑ j, w i * (w j *
      |inner ℝ (x i : EuclideanSpace ℝ (Fin 3)) (x j)| ^ 7) := by
  have e7 : ∀ t : ℝ, |t| ^ (7 : ℝ) = |t| ^ 7 := fun t => by exact_mod_cast Real.rpow_natCast |t| 7
  simp only [pFrameEnergy3, integral_atomic, e7, Finset.mul_sum]

end PFrameR3P7
