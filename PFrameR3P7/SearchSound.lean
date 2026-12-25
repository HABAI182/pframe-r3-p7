module

public import PFrameR3P7.ContactSound

/-!
# Cells of the search
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {S D : ℝ → ℝ → ℝ → ℝ} {H : ℝ} {C0 C1 C2 : ℤ} {M0 M1 M2 : ℕ}

/-- nonnegativity on the sorted part of a cell where the second function is nonnegative -/
def Good (S D : ℝ → ℝ → ℝ → ℝ) (C0 : ℤ) (M0 : ℕ) (C1 : ℤ) (M1 : ℕ) (C2 : ℤ) (M2 : ℕ) : Prop :=
  ∀ X Y Z : ℝ, InB C0 M0 X → InB C1 M1 Y → InB C2 M2 Z → X ≤ Y → Y ≤ Z → Z ≤ 1 →
    0 ≤ D X Y Z → 0 ≤ S X Y Z

theorem good_split0 {A B : ℤ} {M : ℕ} (hA : 2 * C0 + (-1) = A) (hB : 2 * C0 + 1 = B)
    (hM : 2 * M0 = M) (h : Good S D A M C1 M1 C2 M2) (h' : Good S D B M C1 M1 C2 M2) :
    Good S D C0 M0 C1 M1 C2 M2 := by
  subst hA hB hM
  exact fun X Y Z hX hY hZ => hX.split.elim (fun k => h X Y Z k hY hZ) fun k => h' X Y Z k hY hZ
theorem good_split1 {A B : ℤ} {M : ℕ} (hA : 2 * C1 + (-1) = A) (hB : 2 * C1 + 1 = B)
    (hM : 2 * M1 = M) (h : Good S D C0 M0 A M C2 M2) (h' : Good S D C0 M0 B M C2 M2) :
    Good S D C0 M0 C1 M1 C2 M2 := by
  subst hA hB hM
  exact fun X Y Z hX hY hZ => hY.split.elim (fun k => h X Y Z hX k hZ) fun k => h' X Y Z hX k hZ
theorem good_split2 {A B : ℤ} {M : ℕ} (hA : 2 * C2 + (-1) = A) (hB : 2 * C2 + 1 = B)
    (hM : 2 * M2 = M) (h : Good S D C0 M0 C1 M1 A M) (h' : Good S D C0 M0 C1 M1 B M) :
    Good S D C0 M0 C1 M1 C2 M2 := by
  subst hA hB hM
  exact fun X Y Z hX hY hZ => hZ.split.elim (fun k => h X Y Z hX hY k) fun k => h' X Y Z hX hY k
theorem good_ord0 (h : (ordOK C0 M0 C1 M1 && (Nat.blt 0 M0 && Nat.blt 0 M1)) = true) :
    Good S D C0 M0 C1 M1 C2 M2 := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact fun X Y Z hX hY _ hXY _ _ _ => (ordOK_sound h.1 h.2.1 h.2.2 hX hY hXY).elim
theorem good_ord1 (h : (ordOK C1 M1 C2 M2 && (Nat.blt 0 M1 && Nat.blt 0 M2)) = true) :
    Good S D C0 M0 C1 M1 C2 M2 := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact fun X Y Z _ hY hZ _ hYZ _ _ => (ordOK_sound h.1 h.2.1 h.2.2 hY hZ hYZ).elim

/-- the cell is contained in `[-1, 1]` -/
def celOK (C : ℤ) (M : ℕ) : Bool := Nat.blt C.natAbs M
theorem celOK_sound {C : ℤ} {M : ℕ} (h : celOK C M = true) : 0 < M ∧ ∀ {t U : ℝ}, |t| ≤ 1 →
    (M : ℝ) * U = C + t → |U| ≤ 1 := by
  simp only [celOK, Nat.blt_eq] at h
  have hM : 0 < M := (Nat.zero_le _).trans_lt h
  refine ⟨hM, fun {t U} ht hU => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : |(C : ℝ)| + 1 ≤ M := by
    have : ((C.natAbs + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] at this
  have h2 : (M : ℝ) * |U| ≤ M * 1 := by
    have : (M : ℝ) * |U| = |(C : ℝ) + t| := by rw [← hU, abs_mul, Nat.abs_cast]
    rw [this, mul_one]
    exact (abs_add_le _ _).trans ((add_le_add_right ht _).trans h1)
  exact le_of_mul_le_mul_left h2 hM'

/-- what has to be known about a sector -/
structure Sector (S D : ℝ → ℝ → ℝ → ℝ) (H : ℝ) (R Dp : P3) (E : ℕ) (bs : List Bx) : Prop where
  hH : 0 < H
  hR : ∀ x y z, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |H * S x y z - e3 x y z R| ≤ E
  hD : ∀ x y z, e3 x y z Dp = H * D x y z
  hb : ∀ b ∈ bs, ∀ X Y Z, InBx b X Y Z → X ≤ Y → Y ≤ Z → Z ≤ 1 → 0 ≤ D X Y Z → 0 ≤ S X Y Z

theorem good_start {R Dp : P3} {E : ℕ} {bs : List Bx} {T : Tr} (s : Sector S D H R Dp E bs)
    (hc : (celOK C0 M0 && (celOK C1 M1 && celOK C2 M2)) = true)
    (h : start R Dp E C0 M0 C1 M1 C2 M2 (chk bs T) = true) : Good S D C0 M0 C1 M1 C2 M2 := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨m0, b0⟩ := celOK_sound hc.1
  obtain ⟨m1, b1⟩ := celOK_sound hc.2.1
  obtain ⟨m2, b2⟩ := celOK_sound hc.2.2
  simp only [start, mkSt, seqI_eq, seqN_eq] at h
  intro X Y Z hX hY hZ h1 h2 h3 h4
  refine chk_sound (S := S) (D := D) s.hH s.hb T _ ⟨m0, m1, m2, ?_⟩ h X Y Z hX hY hZ h1 h2 h3 h4
  intro x y z X Y Z hx hy hz e0 e1 e2
  have hX' := b0 hx e0
  have hY' := b1 hy e1
  have hZ' := b2 hz e2
  constructor
  · exact tri (tri (tri (s.hR X Y Z hX' hY' hZ') (ax0_close m0 hx hY' hZ' e0 R))
      (ax1_close m1 hx hy hZ' e1 _)) (ax2_close m2 hx hy hz e2 _)
  · have h0 := ax0_close m0 hx hY' hZ' e0 Dp
    rw [s.hD] at h0
    rw [abs_sub_comm] at h0
    exact tri (tri h0 (ax1_close m1 hx hy hZ' e1 (ax0 C0 M0 Dp))) (ax2_close m2 hx hy hz e2 _)

/-- the root cell -/
theorem good_root (h : Good S D 1 2 1 2 1 2) {X Y Z : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ Y) (h2 : Y ≤ Z)
    (h3 : Z ≤ 1) (h4 : 0 ≤ D X Y Z) : 0 ≤ S X Y Z := by
  have cell : ∀ {U : ℝ}, 0 ≤ U → U ≤ 1 → InB 1 2 U := fun {U} a b => by
    refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
    rcases b.lt_or_eq with k | k
    · left; push_cast; linarith
    · exact Or.inr k
  exact h X Y Z (cell h0 (by linarith)) (cell (by linarith) (by linarith))
    (cell (by linarith) h3) h1 h2 h3 h4

end PFrameR3P7.Chk
