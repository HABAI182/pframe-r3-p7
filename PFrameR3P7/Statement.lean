module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The `p`-frame energy on `S² ⊂ ℝ³` and the icosahedron + dodecahedron bound at `p = 7`
-/

@[expose] public section

open MeasureTheory

namespace PFrameR3P7

/-- The unit sphere of `ℝ³`. -/
noncomputable abbrev Sp3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The `p`-frame energy `∬ |⟨x, y⟩|^p dμ(x) dμ(y)` on the unit sphere of `ℝ³`. -/
noncomputable def pFrameEnergy3 (p : ℝ) (μ : ProbabilityMeasure Sp3) : ℝ :=
  ∫ x : Sp3, ∫ y : Sp3,
    |inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))| ^ p
      ∂(μ : Measure Sp3) ∂(μ : Measure Sp3)

/-- The inner product `α = √((5 + 2 √5) / 15)`, a root of `45 α⁴ - 30 α² + 1`. -/
noncomputable def icosaDodecaAlpha : ℝ := √((5 + 2 * √5) / 15)

/-- The sharp constant for `m = 3`, `p = 7`, numerically `0.12486714379944985…`. -/
noncomputable def IcosaDodeca_p7_bound : ℝ :=
  -162950051766899 / 98874621984027660
    - 55977839235063 / 3295820732800922 * icosaDodecaAlpha
    + 807564144277293 / 6591641465601844 * icosaDodecaAlpha ^ 2
    + 411466298097915 / 3295820732800922 * icosaDodecaAlpha ^ 3

end PFrameR3P7
