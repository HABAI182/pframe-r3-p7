module

public import PFrameR3P7.Kernel
public import PFrameR3P7.Attain
public import PFrameR3P7.SectorSound
public import PFrameR3P7.Certs.Cover

/-!
# The sharp lower bound for the `7`-frame energy on `S²` and its attainment by the 16 lines of the
icosahedron and the dodecahedron
-/

@[expose] public section

open MeasureTheory

namespace PFrameR3P7

open Chk

/-- the slack polynomial is nonnegative on the sorted part of both sectors -/
theorem slack_nonneg (neg : Bool) (x y z : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ 1)
    (h4 : 0 ≤ gd (sgn neg) x y z) : 0 ≤ slackV bet den3 lcst neg blocks x y z := by
  have h : 0 ≤ Slk neg x y z := by
    cases neg
    · exact good_root (gp_1_2_1_2_1_2 secp) h0 h1 h2 h3 h4
    · exact good_root (gm_1_2_1_2_1_2 secm) h0 h1 h2 h3 h4
  have hd : (0 : ℝ) < ((3 * den3 : ℤ) : ℝ) := by exact_mod_cast den3_pos
  rw [← f3_slack root_apx.1]
  rw [Slk] at h
  have h' := mul_nonneg h hd.le
  rwa [div_mul_cancel₀ _ hd.ne'] at h'

/-- **Lower bound.** Every Borel probability measure on `S²` has `7`-frame energy at least
`IcosaDodeca_p7_bound`. -/
theorem r3_p7_lower_bound (μ : ProbabilityMeasure Sp3) :
    IcosaDodeca_p7_bound ≤ pFrameEnergy3 7 μ :=
  energy_bound (n := 2) (blocks_kerSOS root_apx)
    (pos_of_mul_pos_right den3_pos (by norm_num)) blocks_symm slack_nonneg bound_eq μ

/-- **Attainment.** The weighted measure on the 16 lines has energy equal to the bound. -/
theorem r3_p7_attained : pFrameEnergy3 7 IcosaDodeca_p7_measure = IcosaDodeca_p7_bound :=
  icosaDodeca_energy

/-- The icosahedron together with the dodecahedron minimises the `7`-frame energy among all
probability measures on `S²`. -/
theorem r3_p7_isLeast :
    IsLeast (Set.range fun μ : ProbabilityMeasure Sp3 => pFrameEnergy3 7 μ)
      IcosaDodeca_p7_bound :=
  ⟨⟨IcosaDodeca_p7_measure, r3_p7_attained⟩, by rintro _ ⟨μ, rfl⟩; exact r3_p7_lower_bound μ⟩

end PFrameR3P7
