module

public import PFrameR3P7.LineSound

/-!
# Soundness of the contact checks
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {θ x y z : ℝ} {A : Ap}

theorem bxOK_sound {C : ℤ} {M : ℕ} {l h : ℤ} (H : bxOK C M l h = true) {X : ℝ}
    (h1 : (l : ℝ) ≤ 67108864 * X) (h2 : 67108864 * X ≤ h) : |(M : ℝ) * X - C| ≤ 1 := by
  simp only [bxOK, Bool.and_eq_true, nonneg_iff] at H
  have a := (Int.cast_le (R := ℝ)).2 H.1
  have b := (Int.cast_le (R := ℝ)).2 H.2
  push_cast at a b
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have c1 := mul_le_mul_of_nonneg_left h1 hM
  have c2 := mul_le_mul_of_nonneg_left h2 hM
  rw [abs_le]; constructor <;> linarith

theorem muOK_sound {c : Ct} (H : muOK c = true) (h0 : 0 < c.M0) (h1 : 0 < c.M1) (h2 : 0 < c.M2)
    {X Y Z : ℝ} (hX : |(c.M0 : ℝ) * X - c.C0| ≤ 1) (hY : |(c.M1 : ℝ) * Y - c.C1| ≤ 1)
    (hZ : |(c.M2 : ℝ) * Z - c.C2| ≤ 1) : 0 ≤ (c.n0 - 1 : ℝ) + c.l0 * X + c.l1 * Y + c.l2 * Z := by
  simp only [muOK, nonneg_iff] at H
  have a := (Int.cast_le (R := ℝ)).2 H
  push_cast [Nat.cast_natAbs, Int.cast_abs] at a
  have p0 : (0 : ℝ) < c.M0 := by exact_mod_cast h0
  have p1 : (0 : ℝ) < c.M1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < c.M2 := by exact_mod_cast h2
  have b0 := mul_le_mul_of_nonneg_right (neg_abs_le_mul (g := (c.l0 : ℝ)) hX) (mul_pos p1 p2).le
  have b1 := mul_le_mul_of_nonneg_right (neg_abs_le_mul (g := (c.l1 : ℝ)) hY) (mul_pos p0 p2).le
  have b2 := mul_le_mul_of_nonneg_right (neg_abs_le_mul (g := (c.l2 : ℝ)) hZ) (mul_pos p0 p1).le
  refine nonneg_of_mul_nonneg_right (a := (c.M0 : ℝ) * (c.M1 * c.M2)) ?_ (by positivity)
  linarith

theorem fit3_lft (neg : Bool) : fit3 16 (lft (Di neg)) = true := by cases neg <;> decide +kernel

/-- the data extracted from the exact check at a coplanar contact -/
theorem cop_sound (h : Root A θ) {d : ℤ} (hd : 0 < d) {S : Q3} (hS : fit3 16 S = true) {neg : Bool}
    {c : Ct} {u0 u1 u2 : ℝ} (hD0 : 0 < c.D0) (hD1 : 0 < c.D1) (hD2 : 0 < c.D2)
    (h0 : (c.D0 : ℝ) * u0 = ez θ c.X0) (h1 : (c.D1 : ℝ) * u1 = ez θ c.X1)
    (h2 : (c.D2 : ℝ) * u2 = ez θ c.X2)
    (H : copOK A d neg c (ev2 c.X2 c.D2 S) (ev2 c.X2 c.D2 (dD2 zcons qk S)) = true) :
    f3 θ u0 u1 u2 S = 0 ∧ e3 u0 u1 u2 (Di neg) = 0 ∧ ∃ m : ℝ, |m - c.n0| ≤ 1 ∧
      717897987691852588770249 / (d : ℝ) * f3 θ u0 u1 u2 (dD0 zcons qk S)
        = (m + c.l0 * u0 + c.l1 * u1 + c.l2 * u2) * e3 u0 u1 u2 (dD0 consI isk (Di neg)) ∧
      717897987691852588770249 / (d : ℝ) * f3 θ u0 u1 u2 (dD1 zcons qk S)
        = (m + c.l0 * u0 + c.l1 * u1 + c.l2 * u2) * e3 u0 u1 u2 (dD1 consI isk (Di neg)) ∧
      717897987691852588770249 / (d : ℝ) * f3 θ u0 u1 u2 (dD2 zcons qk S)
        = (m + c.l0 * u0 + c.l1 * u1 + c.l2 * u2) * e3 u0 u1 u2 (dD2 consI isk (Di neg)) := by
  obtain ⟨s, hs, es⟩ := valC_sound h.sq hS h0 h1 h2
  obtain ⟨g, hg, eg⟩ := valC_sound h.sq (fit3_lft neg) h0 h1 h2
  simp only [copOK, valD, es, eg, zf_eq, Bool.and_eq_true] at H
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  have a1 := isz_ez (θ := θ) a1
  have a2 := isz_ez (θ := θ) a2
  have a3 := isz_ez (θ := θ) a3
  have a4 := isz_ez (θ := θ) a4
  have a5 := zpos_sound h a5
  have a6 := znn_sound h a6
  have a7 := znn_sound h a7
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have p0 : (0 : ℝ) < c.D0 := by exact_mod_cast hD0
  have p1 : (0 : ℝ) < c.D1 := by exact_mod_cast hD1
  have p2 : (0 : ℝ) < c.D2 := by exact_mod_cast hD2
  have hE : (0 : ℝ) < ((c.D0 * (c.D1 * c.D2) : ℕ) : ℝ) := by push_cast; positivity
  have hK := pow_pos hE 16
  simp only [ez_add, ez_sc, ez_mul h.sq, ez_int, hs.v, hs.g0, hs.g1, hs.g2, hg.v, hg.g0, hg.g1,
    hg.g2, f3_lft, f3_lft0, f3_lft1, f3_lft2, ← h0, ← h1, ← h2] at a1 a2 a3 a4 a5 a6 a7
  set K : ℝ := ((c.D0 * (c.D1 * c.D2) : ℕ) : ℝ) ^ 16 with hKd
  push_cast at a3 a4 a5 a6 a7
  set S0 := f3 θ u0 u1 u2 (dD0 zcons qk S)
  set S1 := f3 θ u0 u1 u2 (dD1 zcons qk S)
  set S2 := f3 θ u0 u1 u2 (dD2 zcons qk S)
  set G0 := e3 u0 u1 u2 (dD0 consI isk (Di neg))
  set G1 := e3 u0 u1 u2 (dD1 consI isk (Di neg))
  set G2 := e3 u0 u1 u2 (dD2 consI isk (Di neg))
  have b1 := (mul_eq_zero.1 a1).resolve_left hK.ne'
  have b2 := (mul_eq_zero.1 a2).resolve_left hK.ne'
  have b3 : S0 * G2 = S2 * G0 := by
    refine mul_left_cancel₀ (mul_pos hK hK).ne' ?_; linarith
  have b4 : S1 * G2 = S2 * G1 := by
    refine mul_left_cancel₀ (mul_pos hK hK).ne' ?_; linarith
  have b5 : 0 < -G2 := by
    refine pos_of_mul_pos_right (a := K) ?_ hK.le; linarith
  have g2 : G2 ≠ 0 := by intro k; rw [k] at b5; simp at b5
  refine ⟨b1, b2, 717897987691852588770249 * S2 / (d * G2) - (c.l0 * u0 + c.l1 * u1 + c.l2 * u2),
    ?_, ?_, ?_, ?_⟩
  · set lam := 717897987691852588770249 * S2 / (d * G2) with hl
    have e2 : 717897987691852588770249 * S2 = d * lam * G2 := by rw [hl]; field_simp
    have hP : 0 < (d : ℝ) * (c.D0 * (c.D1 * c.D2)) * (K * -G2) := by positivity
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ hP
      linear_combination a7 - (c.D0 * (c.D1 * c.D2) * K : ℝ) * e2
    · refine le_of_mul_le_mul_left ?_ hP
      linear_combination a6 + (c.D0 * (c.D1 * c.D2) * K : ℝ) * e2
  · field_simp; linear_combination 717897987691852588770249 * b3
  · field_simp; linear_combination 717897987691852588770249 * b4
  · field_simp; ring

/-- nonnegativity of the slack on the box of a contact -/
theorem contact_nonneg (h : Root A θ) {d0 d : ℤ} (hd : 0 < d) (hd0 : d = 3 * d0) {S : Q3} {R : P3}
    (hn : near3 A 17 d S R = true) (hS : fit3 16 S = true) {neg : Bool} {t : ℕ} {c : Ct} {b : Bx}
    (hc : conX A d0 neg t c (ev2 c.X2 c.D2 S) (ev2 c.X2 c.D2 (dD2 zcons qk S)) = true)
    (hh : hesOK R neg t c b = true) {X Y Z : ℝ} (hb : InBx b X Y Z) (hX : X ≤ 1) (hY : Y ≤ 1)
    (hZ : Z ≤ 1) (hD : 0 ≤ e3 X Y Z (Di neg)) :
    0 ≤ 717897987691852588770249 / (d : ℝ) * f3 θ X Y Z S := by
  simp only [conX, ptOK, Bool.and_eq_true] at hc
  obtain ⟨⟨i0, i1, i2⟩, hc⟩ := hc
  obtain ⟨hD0, hM0, hC0, u0, eu0, v0, w0, q0⟩ := inOK_sound h i0
  obtain ⟨hD1, hM1, hC1, u1, eu1, v1, w1, q1⟩ := inOK_sound h i1
  obtain ⟨hD2, hM2, hC2, u2, eu2, v2, w2, q2⟩ := inOK_sound h i2
  simp only [hesOK, Bool.and_eq_true, fi3_eq, seqN_eq] at hh
  obtain ⟨⟨o0, o1, o2⟩, hl, hf, hq⟩ := hh
  have r0 := bxOK_sound o0 hb.1.1 hb.1.2
  have r1 := bxOK_sound o1 hb.2.1.1 hb.2.1.2
  have r2 := bxOK_sound o2 hb.2.2.1 hb.2.2.2
  have pos : ∀ {C : ℤ} {M : ℕ} {V : ℝ}, 0 < M → 0 < C → |(M : ℝ) * V - C| ≤ 1 → 0 ≤ V :=
    fun {C M V} hM hC hV => by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
      exact nonneg_of_mul_nonneg_right (by linarith [(abs_le.1 hV).1]) hM'
  have s0 : Seg c.C0 c.M0 u0 X := ⟨hM0, v0, w0, pos hM0 hC0 r0, hX, q0, r0⟩
  have s1 : Seg c.C1 c.M1 u1 Y := ⟨hM1, v1, w1, pos hM1 hC1 r1, hY, q1, r1⟩
  have s2 : Seg c.C2 c.M2 u2 Z := ⟨hM2, v2, w2, pos hM2 hC2 r2, hZ, q2, r2⟩
  have eK : Nat.pow (c.M0 * (c.M1 * c.M2)) 16 = (c.M0 * (c.M1 * c.M2)) ^ 16 := rfl
  have hK : 0 < Nat.pow (c.M0 * (c.M1 * c.M2)) 16 :=
    Nat.pow_pos (Nat.mul_pos hM0 (Nat.mul_pos hM1 hM2))
  have eL : ∀ u v w : ℝ, e3 u v w (lagr R neg c)
      = e3 u v w R - (c.n0 + c.l0 * u + c.l1 * v + c.l2 * w) * e3 u v w (Di neg) := fun u v w => by
    rw [lagr, e3_add, e3_mulLin]; push_cast; ring
  have hW : ∀ x y z u v w : ℝ, (c.M0 : ℝ) * u = c.C0 + x → (c.M1 : ℝ) * v = c.C1 + y →
      (c.M2 : ℝ) * w = c.C2 + z →
      e3 x y z (sh2 c.C2 c.M2 (sh1 c.C1 c.M1 (sh0 c.C0 c.M0 (lagr R neg c))))
        = (Nat.pow (c.M0 * (c.M1 * c.M2)) 16 : ℕ) * (e3 u v w R
          - (c.n0 + c.l0 * u + c.l1 * v + c.l2 * w) * e3 u v w (Di neg)) :=
    fun x y z u v w a0 a1 a2 => by
      rw [e3_shift a0 a1 a2 hf, eL, eK, Nat.cast_pow]
  have n2 := fun x y z hx hy hz => near2_of (x := x) (y := y) (z := z) h hd hn hx hy hz
  have zz : lin0 c = true → c.n0 = 0 ∧ c.l0 = 0 ∧ c.l1 = 0 ∧ c.l2 = 0 := fun k => by
    simpa only [lin0, Bool.and_eq_true, iz0_iff] using k
  obtain ⟨s, hs, es⟩ := valC_sound h.sq hS eu0 eu1 eu2
  have hE : (0 : ℝ) < ((c.D0 * (c.D1 * c.D2) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos hD0 (Nat.mul_pos hD1 hD2))
  have hK2 := pow_pos hE 16
  have van : ∀ {v : Zr} {w : ℝ}, isz v = true →
      ez θ v = ((c.D0 * (c.D1 * c.D2) : ℕ) : ℝ) ^ 16 * w → w = 0 := fun {v w} hv e => by
    rw [isz_ez hv] at e; exact (mul_eq_zero.1 e.symm).resolve_left hK2.ne'
  match t with
  | 0 =>
    have hc' : inrOK c (ev2 c.X2 c.D2 S) (ev2 c.X2 c.D2 (dD2 zcons qk S)) = true := hc
    simp only [inrOK, es, Bool.and_eq_true] at hc'
    obtain ⟨z0, z1, z2, z3⟩ := zz hl
    have := core2 (m0 := 0) hK hq hW n2 (by simp [z0]) s0 s1 s2 (van hc'.1 hs.v)
      (Or.inr ⟨rfl, by simp [z1], by simp [z2], by simp [z3]⟩)
      (by rw [van hc'.2.1 hs.g0]; simp [z1, z2, z3])
      (by rw [van hc'.2.2.1 hs.g1]; simp [z1, z2, z3])
      (by rw [van hc'.2.2.2 hs.g2]; simp [z1, z2, z3])
    simpa [z1, z2, z3] using this
  | 1 =>
    have hc' : copOK A (3 * d0) neg c (ev2 c.X2 c.D2 S)
      (ev2 c.X2 c.D2 (dD2 zcons qk S)) = true := hc
    rw [← hd0] at hc'
    obtain ⟨k0, k1, m, hm, g0, g1, g2⟩ := cop_sound h hd hS hD0 hD1 hD2 eu0 eu1 eu2 hc'
    have := core2 hK hq hW n2 hm s0 s1 s2 k0 (Or.inl k1) g0 g1 g2
    refine le_trans (mul_nonneg ?_ hD) this
    have := muOK_sound hl hM0 hM1 hM2 r0 r1 r2
    linarith [(abs_le.1 hm).1]
  | t + 2 =>
    have hc' : corOK c (ev2 c.X2 c.D2 S) (ev2 c.X2 c.D2 (dD2 zcons qk S)) = true := hc
    simp only [corOK, es, Bool.and_eq_true] at hc'
    obtain ⟨⟨c0, c1, c2⟩, c3⟩ := hc'
    obtain ⟨z0, z1, z2, z3⟩ := zz hl
    have one : ∀ {D : ℕ} {V : Zr} {u : ℝ}, 0 < D → (D : ℝ) * u = ez θ V →
        isz (zradd ⟨D, 0, 0, 0⟩ (zrsc (-1) V)) = true → u = 1 := fun {D V u} hD e k => by
      have k := isz_ez (θ := θ) k
      rw [ez_add, ez_int, ez_sc, ← e] at k
      have hD' : (D : ℝ) ≠ 0 := by positivity
      refine mul_left_cancel₀ hD' ?_
      push_cast at k; linarith
    obtain rfl := one hD0 eu0 c0
    obtain rfl := one hD1 eu1 c1
    obtain rfl := one hD2 eu2 c2
    refine core1 hK hq (fun x y z u v w a0 a1 a2 => ?_)
      (fun x y z hx hy hz => near1_of h hd hn hx hy hz) s0 s1 s2 (van c3 hs.v)
    rw [hW x y z u v w a0 a1 a2]; simp [z0, z1, z2, z3]

/-! ### Groups of contacts -/

theorem hesAll_get {R : P3} {neg : Bool} (l : List (ℕ × Ct)) :
    ∀ bs, hesAll R neg l bs = true → ∀ b ∈ bs, ∃ p ∈ l, hesOK R neg p.1 p.2 b = true := by
  induction l with
  | nil =>
    intro bs h b hb
    have h' : bs.isEmpty = true := h
    rw [List.isEmpty_iff.1 h'] at hb
    cases hb
  | cons c l ih =>
    intro bs h b hb
    cases bs with
    | nil => cases hb
    | cons b' bs =>
      have h' : (hesOK R neg c.1 c.2 b' && hesAll R neg l bs) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨c, List.mem_cons_self, h'.1⟩
      · obtain ⟨p, hp, k⟩ := ih bs h'.2 b hb
        exact ⟨p, List.mem_cons_of_mem _ hp, k⟩

/-- the exact statement attached to a contact -/
def Exct (A : Ap) (d : ℤ) (neg : Bool) (S : Q3) (p : ℕ × Ct) : Prop :=
  conX A d neg p.1 p.2 (ev2 p.2.X2 p.2.D2 S) (ev2 p.2.X2 p.2.D2 (dD2 zcons qk S)) = true

theorem grp_sound {d : ℤ} {l : Zr} {neg : Bool} {bl : List Blk} {X : Zr} {D : ℕ}
    {cs : List (ℕ × Ct)} (H : grpOK A d l neg bl X D cs = true)
    (hl : ∀ p ∈ cs, p.2.last X D = p.2) :
    fit3 16 (slackQ d l neg bl) = true ∧ ∀ p ∈ cs, Exct A d neg (slackQ d l neg bl) p := by
  simp only [grpOK, fr3_eq, fr2_eq, Bool.and_eq_true, List.all_eq_true] at H
  refine ⟨H.1, fun p hp => ?_⟩
  have := H.2 p hp
  have e := hl p hp
  have e1 : X = p.2.X2 := congrArg Ct.X2 e
  have e2 : D = p.2.D2 := congrArg Ct.D2 e
  rw [e] at this
  subst e1; subst e2
  exact this

end PFrameR3P7.Chk
