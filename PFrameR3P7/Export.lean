module

public import PFrameR3P7.Main

/-!
# Explicit point-mass measure expansion for icosahedron + dodecahedron (`p = 7`)

This standalone audit module exports the explicit weighted sum of Dirac point masses for the
attaining probability measure and restates `pFrameEnergy3` explicitly as the double spherical
integral, without modifying any certified proof shard.
-/

@[expose] public section

open MeasureTheory

namespace PFrameR3P7

/-- Explicit point-mass expansion of `IcosaDodeca_p7_measure` over the 6 icosahedral lines and the
10 dual dodecahedral lines. -/
theorem IcosaDodeca_p7_measure_eq_sum :
    (IcosaDodeca_p7_measure : Measure Sp3) =
      (∑ i : Fin 6,
          ENNReal.ofReal (icoMass / 6) • Measure.dirac (linePoints (Sum.inl i))) +
      (∑ j : Fin 10,
          ENNReal.ofReal (dodMass / 10) • Measure.dirac (linePoints (Sum.inr j))) := by
  dsimp only [IcosaDodeca_p7_measure, atomicMeasure, ProbabilityMeasure.coe_mk]
  rw [Fintype.sum_sum_type]
  simp only [lineWeight, Sum.elim_inl, Sum.elim_inr]

/-- Explicit unfolding of `pFrameEnergy3` matching `PFrameEnergy.pFrameEnergy 3`. -/
theorem pFrameEnergy3_eq_integral (p : ℝ) (μ : ProbabilityMeasure Sp3) :
    pFrameEnergy3 p μ =
      ∫ x : Sp3, ∫ y : Sp3,
        |inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))| ^ p
          ∂(μ : Measure Sp3) ∂(μ : Measure Sp3) :=
  rfl

end PFrameR3P7
