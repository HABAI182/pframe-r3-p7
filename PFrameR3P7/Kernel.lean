module

public import PFrameR3P7.Reduction
public import PFrameR3P7.Harmonic
public import PFrameR3P7.ExactData

/-!
# The eight certificate blocks form a positive semidefinite kernel on `S²`
-/

@[expose] public section

namespace PFrameR3P7

open Chk

theorem tm0_eq (a b t : ℝ) :
    tmV a b t tm0 = 1 * Z2 0 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm1_eq (a b t : ℝ) :
    tmV a b t tm1 = 1 * Z2 1 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm2_eq (a b t : ℝ) :
    tmV a b t tm2 = 1 * Z2 2 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm3_eq (a b t : ℝ) :
    tmV a b t tm3 = 1 * Z2 3 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm4_eq (a b t : ℝ) :
    tmV a b t tm4 = 1 * Z2 4 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm5_eq (a b t : ℝ) :
    tmV a b t tm5 = 1 * Z2 5 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm6_eq (a b t : ℝ) :
    tmV a b t tm6 = 1 * Z2 6 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem tm7_eq (a b t : ℝ) :
    tmV a b t tm7 = 1 * Z2 7 (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)) := by
  simp only [tmV, tm7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Z2]
  push_cast
  ring

theorem blocks_ok : blOK apx blocks = true := by decide +kernel

theorem blocks_kerSOS (h : Root apx bet) : KerSOS 2 bet blocks := by
  have hw : ∀ k ∈ blocks, ∀ q ∈ k.sq, 0 ≤ ez bet q.w := fun k hk q hq =>
    znn_sound h (List.all_eq_true.1 (List.all_eq_true.1 blocks_ok k hk) q hq)
  have h7 : KerSOS 2 bet
      [⟨1, tm7, pl7, sq7⟩] :=
    KerSOS.nil.cons (Z2 7) (c := 1) zero_le_one (sos2 7) tm7_eq (hw _ (by simp [blocks]))
  have h6 : KerSOS 2 bet
      [⟨0, tm6, pl6, sq6⟩, ⟨1, tm7, pl7, sq7⟩] :=
    h7.cons (Z2 6) (c := 1) zero_le_one (sos2 6) tm6_eq (hw _ (by simp [blocks]))
  have h5 : KerSOS 2 bet
      [⟨1, tm5, pl5, sq5⟩, ⟨0, tm6, pl6, sq6⟩, ⟨1, tm7, pl7, sq7⟩] :=
    h6.cons (Z2 5) (c := 1) zero_le_one (sos2 5) tm5_eq (hw _ (by simp [blocks]))
  have h4 : KerSOS 2 bet
      [⟨0, tm4, pl4, sq4⟩, ⟨1, tm5, pl5, sq5⟩, ⟨0, tm6, pl6, sq6⟩, ⟨1, tm7, pl7, sq7⟩] :=
    h5.cons (Z2 4) (c := 1) zero_le_one (sos2 4) tm4_eq (hw _ (by simp [blocks]))
  have h3 : KerSOS 2 bet
      [⟨1, tm3, pl3, sq3⟩, ⟨0, tm4, pl4, sq4⟩, ⟨1, tm5, pl5, sq5⟩, ⟨0, tm6, pl6, sq6⟩,
        ⟨1, tm7, pl7, sq7⟩] :=
    h4.cons (Z2 3) (c := 1) zero_le_one (sos2 3) tm3_eq (hw _ (by simp [blocks]))
  have h2 : KerSOS 2 bet
      [⟨0, tm2, pl2, sq2⟩, ⟨1, tm3, pl3, sq3⟩, ⟨0, tm4, pl4, sq4⟩, ⟨1, tm5, pl5, sq5⟩,
        ⟨0, tm6, pl6, sq6⟩, ⟨1, tm7, pl7, sq7⟩] :=
    h3.cons (Z2 2) (c := 1) zero_le_one (sos2 2) tm2_eq (hw _ (by simp [blocks]))
  have h1 : KerSOS 2 bet
      [⟨1, tm1, pl1, sq1⟩, ⟨0, tm2, pl2, sq2⟩, ⟨1, tm3, pl3, sq3⟩, ⟨0, tm4, pl4, sq4⟩,
        ⟨1, tm5, pl5, sq5⟩, ⟨0, tm6, pl6, sq6⟩, ⟨1, tm7, pl7, sq7⟩] :=
    h2.cons (Z2 1) (c := 1) zero_le_one (sos2 1) tm1_eq (hw _ (by simp [blocks]))
  have h0 : KerSOS 2 bet
      [⟨0, tm0, pl0, sq0⟩, ⟨1, tm1, pl1, sq1⟩, ⟨0, tm2, pl2, sq2⟩, ⟨1, tm3, pl3, sq3⟩,
        ⟨0, tm4, pl4, sq4⟩, ⟨1, tm5, pl5, sq5⟩, ⟨0, tm6, pl6, sq6⟩, ⟨1, tm7, pl7, sq7⟩] :=
    h1.cons (Z2 0) (c := 1) zero_le_one (sos2 0) tm0_eq (hw _ (by simp [blocks]))
  exact h0

theorem blocks_symm (a b t : ℝ) : kerV bet a b t blocks = kerV bet b a t blocks := by
  refine kerV_symm (fun k hk a b t => ?_) a b t
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [tm0_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm1_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm2_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm3_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm4_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm5_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm6_eq, mul_comm a b, mul_comm (1 - a ^ 2)]
  · simp only [tm7_eq, mul_comm a b, mul_comm (1 - a ^ 2)]

theorem bet_eq : bet = 15 * icosaDodecaAlpha := by
  unfold bet icosaDodecaAlpha
  rw [show 75 + 30 * √5 = 15 ^ 2 * ((5 + 2 * √5) / 15) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem bound_eq : ez bet lcst = -(3 * (den3 : ℝ) * IcosaDodeca_p7_bound) := by
  have ha : lcst.a * 494373109920138300 = -(3 * den3 * (-814750258834495)) := by
    decide +kernel
  have hb : lcst.b * 494373109920138300 = -(3 * den3 * (-559778392350630)) := by
    decide +kernel
  have hc : lcst.c * 494373109920138300 = -(3 * den3 * 269188048092431) := by
    decide +kernel
  have hd : lcst.d * 494373109920138300 = -(3 * den3 * 18287391026574) := by
    decide +kernel
  have ka : (lcst.a : ℝ) * 494373109920138300
      = -(3 * den3 * (-814750258834495)) := by exact_mod_cast ha
  have kb : (lcst.b : ℝ) * 494373109920138300
      = -(3 * den3 * (-559778392350630)) := by exact_mod_cast hb
  have kc : (lcst.c : ℝ) * 494373109920138300
      = -(3 * den3 * 269188048092431) := by exact_mod_cast hc
  have kd : (lcst.d : ℝ) * 494373109920138300
      = -(3 * den3 * 18287391026574) := by exact_mod_cast hd
  have ha' : icosaDodecaAlpha = bet / 15 := by rw [bet_eq]; ring
  simp only [ez, IcosaDodeca_p7_bound, ha']
  linear_combination (1 / 494373109920138300 : ℝ) * (ka + bet * kb + bet * bet * kc
    + bet * (bet * bet) * kd)

end PFrameR3P7
