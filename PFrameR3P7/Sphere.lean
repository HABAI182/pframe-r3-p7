module

public import PFrameR3P7.Statement

/-!
# The unit sphere of `ℝ^m`
-/

@[expose] public section

namespace PFrameR3P7

/-- The unit sphere of `ℝ^m`; `Sp 3` is `Sp3` by definition. -/
noncomputable abbrev Sp (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

end PFrameR3P7
