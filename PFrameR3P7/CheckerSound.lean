module

public import PFrameR3P7.ListPoly

/-!
# Soundness of the search-tree checker
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {x y z : ℝ}

theorem pd_sound {a b c d e f : ℤ} (h : pd a b c d e f = true) (u v w : ℝ) :
    0 ≤ (a : ℝ) * u ^ 2 + b * v ^ 2 + c * w ^ 2 + d * (u * v) + e * (u * w) + f * (v * w) := by
  simp only [pd, Bool.and_eq_true, pos_iff, isub] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2' : 0 < 4 * (a * b) - d * d := h2
  have k1 : (0 : ℝ) < a := by exact_mod_cast h1
  have k2 : (0 : ℝ) < 4 * (a * b) - d * d := by exact_mod_cast h2'
  have k3 : (0 : ℝ) <
      4 * (a * (b * c)) + d * (e * f) - a * (f * f) - b * (e * e) - c * (d * d) := by
    exact_mod_cast h3
  have key : 4 * (a : ℝ) * (4 * (a * b) - d * d) *
      ((a : ℝ) * u ^ 2 + b * v ^ 2 + c * w ^ 2 + d * (u * v) + e * (u * w) + f * (v * w)) =
      (4 * (a * b) - d * d) * (2 * a * u + d * v + e * w) ^ 2
      + ((4 * (a * b) - d * d) * v + (2 * a * f - d * e) * w) ^ 2
      + 4 * a * (4 * (a * (b * c)) + d * (e * f) - a * (f * f) - b * (e * e) - c * (d * d))
        * w ^ 2 := by
    ring
  have : 0 ≤ 4 * (a : ℝ) * (4 * (a * b) - d * d) *
      ((a : ℝ) * u ^ 2 + b * v ^ 2 + c * w ^ 2 + d * (u * v) + e * (u * w) + f * (v * w)) := by
    rw [key]; positivity
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- quadratic part of a polynomial -/
def Low.val (l : Low) (x y z : ℝ) : ℝ :=
  l.a + l.g0 * x + l.g1 * y + l.g2 * z + l.h00 * x ^ 2 + l.h11 * y ^ 2 + l.h22 * z ^ 2
    + l.h01 * (x * y) + l.h02 * (x * z) + l.h12 * (y * z)

theorem neg_abs_le_mul {g x : ℝ} (hx : |x| ≤ 1) : -|g| ≤ g * x := by
  have := neg_abs_le (g * x)
  rw [abs_mul] at this
  nlinarith [abs_nonneg g]

theorem quadOK_sound {l : Low} {E : ℕ} {X0 X1 X2 : ℤ} {d : ℕ} (h : quadOK l E X0 X1 X2 d = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : (l.rest + E : ℝ) ≤ l.val x y z := by
  simp only [quadOK, seqI_eq, Bool.and_eq_true, nonneg_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hq := pd_sound h1 (1024 * x - X0) (1024 * y - X1) (1024 * z - X2)
  have h3 := (Int.cast_le (R := ℝ)).2 h2
  push_cast [nab_cast, Int.ofNat_eq_natCast] at h3 hq
  have g0 := neg_abs_le_mul
    (g := 1024 * (l.g0 : ℝ) + (2 * ((l.h00 + d) * X0) + (l.h01 * X1 + l.h02 * X2))) hx
  have g1 := neg_abs_le_mul
    (g := 1024 * (l.g1 : ℝ) + (2 * ((l.h11 + d) * X1) + (l.h01 * X0 + l.h12 * X2))) hy
  have g2 := neg_abs_le_mul
    (g := 1024 * (l.g2 : ℝ) + (2 * ((l.h22 + d) * X2) + (l.h02 * X0 + l.h12 * X1))) hz
  have sq : ∀ {t : ℝ}, |t| ≤ 1 → (d : ℝ) * t ^ 2 ≤ d := fun {t} ht => by
    have : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
    exact mul_le_of_le_one_right (Nat.cast_nonneg d) this
  have s0 := sq hx
  have s1 := sq hy
  have s2 := sq hz
  unfold Low.val
  linarith

theorem mb {m A : ℝ} {s : ℕ} (hm : |m| ≤ 1) (hA : |A| ≤ s) : |m * A| ≤ s := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hA

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

theorem e1_split (p : P1) : e1 z p = (hd 0 p : ℤ) + z * e1 z (tl p) :=
  lev_split (e := fun a : ℤ => (a : ℝ)) Int.cast_zero p
theorem e2_split (p : P2) : e2 y z p = e1 z (hd [] p) + y * e2 y z (tl p) :=
  lev_split (e := e1 z) rfl p
theorem e3_split (p : P3) : e3 x y z p = e2 y z (hd [] p) + x * e3 x y z (tl p) :=
  lev_split (e := e2 y z) rfl p

theorem low_sound (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (p : P3) :
    |e3 x y z p - (low p).val x y z| ≤ (low p).rest := by
  have key : e3 x y z p - (low p).val x y z =
      (z * (z * z)) * e1 z (tl (tl (tl (hd [] (hd [] p)))))
      + ((y * (z * z)) * e1 z (tl (tl (hd [] (tl (hd [] p)))))
      + (((y * y) * z) * e1 z (tl (hd [] (tl (tl (hd [] p)))))
      + ((y * (y * y)) * e2 y z (tl (tl (tl (hd [] p))))
      + ((x * (z * z)) * e1 z (tl (tl (hd [] (hd [] (tl p)))))
      + ((x * (y * z)) * e1 z (tl (hd [] (tl (hd [] (tl p)))))
      + ((x * (y * y)) * e2 y z (tl (tl (hd [] (tl p))))
      + (((x * x) * z) * e1 z (tl (hd [] (hd [] (tl (tl p)))))
      + (((x * x) * y) * e2 y z (tl (hd [] (tl (tl p))))
      + (x * (x * x)) * e3 x y z (tl (tl (tl p))))))))))) := by
    rw [e3_split p, e3_split (tl p), e3_split (tl (tl p)), e2_split (hd [] p),
      e2_split (tl (hd [] p)), e2_split (tl (tl (hd [] p))), e2_split (hd [] (tl p)),
      e2_split (tl (hd [] (tl p))), e2_split (hd [] (tl (tl p))),
      e1_split (hd [] (hd [] p)), e1_split (tl (hd [] (hd [] p))),
      e1_split (tl (tl (hd [] (hd [] p)))),
      e1_split (hd [] (tl (hd [] p))), e1_split (tl (hd [] (tl (hd [] p)))),
      e1_split (hd [] (tl (tl (hd [] p)))), e1_split (hd [] (hd [] (tl p))),
      e1_split (tl (hd [] (hd [] (tl p)))), e1_split (hd [] (tl (hd [] (tl p)))),
      e1_split (hd [] (hd [] (tl (tl p))))]
    simp only [low, Low.val]
    ring
  rw [key]
  have m := @abs_mul_le_one
  have ad : ∀ {a b : ℝ} {s t : ℕ}, |a| ≤ s → |b| ≤ t → |a + b| ≤ ((s + t : ℕ) : ℝ) :=
    fun {a b s t} h1 h2 => by push_cast; exact (abs_add_le a b).trans (add_le_add h1 h2)
  exact ad (mb (m hz (m hz hz)) (sa1_abs hz _)) (ad (mb (m hy (m hz hz)) (sa1_abs hz _))
    (ad (mb (m (m hy hy) hz) (sa1_abs hz _)) (ad (mb (m hy (m hy hy)) (sa2_abs hy hz _))
    (ad (mb (m hx (m hz hz)) (sa1_abs hz _)) (ad (mb (m hx (m hy hz)) (sa1_abs hz _))
    (ad (mb (m hx (m hy hy)) (sa2_abs hy hz _)) (ad (mb (m (m hx hx) hz) (sa1_abs hz _))
    (ad (mb (m (m hx hx) hy) (sa2_abs hy hz _))
      (mb (m hx (m hx hx)) (sa3_abs hx hy hz _))))))))))

theorem quad_nonneg {p : P3} {E : ℕ} {X0 X1 X2 : ℤ} {d : ℕ}
    (h : quadOK (low p) E X0 X1 X2 d = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    {v : ℝ} (hv : |v - e3 x y z p| ≤ E) : 0 ≤ v := by
  have h1 := quadOK_sound h hx hy hz
  have h2 := abs_le.1 (low_sound hx hy hz p)
  have h3 := abs_le.1 hv
  linarith [h2.1, h3.1]

/-- the constant term dominates -/
theorem const_close (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (p : P3) :
    |e3 x y z p - (hd 0 (hd [] (hd [] p)) : ℤ)|
      ≤ sa3 p - |((hd 0 (hd [] (hd [] p)) : ℤ) : ℝ)| := by
  rcases p with _ | ⟨_ | ⟨_ | ⟨a, r⟩, q⟩, p⟩
  · simp [e3, lev, hd, sa3, lsum_nil]
  · have := mb hx (sa3_abs hx hy hz p)
    simpa [e3_cons, e2, lev, hd, sa3, sa2, lsum_nil, lsum_cons] using this
  · have h1 := mb hx (sa3_abs hx hy hz p)
    have h2 := mb hy (sa2_abs hy hz q)
    have h3 := abs_add_le (y * e2 y z q) (x * e3 x y z p)
    have h4 : (sa3 (([] :: q) :: p) : ℝ) = sa2 q + sa3 p := by
      simp [sa3, sa2, sa1, lsum_nil, lsum_cons]
    rw [h4, e3_cons, e2_cons]
    simp only [hd, e1, lev, Int.cast_zero, abs_zero, sub_zero, zero_add]
    linarith
  · have h0 := mb hz (sa1_abs hz r)
    have h1 := mb hx (sa3_abs hx hy hz p)
    have h2 := mb hy (sa2_abs hy hz q)
    have h3 := abs_add_le (z * e1 z r + y * e2 y z q) (x * e3 x y z p)
    have h5 := abs_add_le (z * e1 z r) (y * e2 y z q)
    have h4 : (sa3 (((a :: r) :: q) :: p) : ℝ) = |(a : ℝ)| + sa1 r + sa2 q + sa3 p := by
      have : sa3 (((a :: r) :: q) :: p) = a.natAbs + sa1 r + sa2 q + sa3 p := rfl
      rw [this]; push_cast [Nat.cast_natAbs]; ring
    rw [h4, e3_cons, e2_cons, e1_cons]
    simp only [hd]
    have h6 : (a : ℝ) + z * e1 z r + y * e2 y z q + x * e3 x y z p - a
        = z * e1 z r + y * e2 y z q + x * e3 x y z p := by ring
    rw [h6]
    linarith

theorem e3_mulLin (m0 m1 m2 m3 : ℤ) (q : P3) :
    e3 x y z (mulLin m0 m1 m2 m3 q) = (m0 + m1 * x + m2 * y + m3 * z) * e3 x y z q := by
  have h1 : ∀ p : P3, e3 x y z ([] :: p) = x * e3 x y z p := fun p => by
    simp [e3_cons, e2, lev]
  have h2 : ∀ p : P3, e3 x y z (smap List.cons (fun r => [] :: r) p) = y * e3 x y z p :=
    lev_smap (e := e2 y z) (e' := e2 y z) cons_eq fun a => by simp [e2_cons, e1, lev]
  have h3 : ∀ p : P3,
      e3 x y z (smap List.cons (smap List.cons fun r => 0 :: r) p) = z * e3 x y z p :=
    lev_smap (e := e2 y z) (e' := e2 y z) cons_eq
      (lev_smap (e := e1 z) (e' := e1 z) cons_eq fun a => by simp [e1_cons])
  simp only [mulLin, e3_add, h1, h2, h3, e3_mul]
  ring

/-- the state encloses `H S` and `H D` on its box -/
structure Inv (S D : ℝ → ℝ → ℝ → ℝ) (H : ℝ) (s : St) : Prop where
  h0 : 0 < s.M0
  h1 : 0 < s.M1
  h2 : 0 < s.M2
  close : ∀ x y z X Y Z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → (s.M0 : ℝ) * X = s.C0 + x →
    (s.M1 : ℝ) * Y = s.C1 + y → (s.M2 : ℝ) * Z = s.C2 + z →
    |H * S X Y Z - e3 x y z s.P| ≤ s.E ∧ |H * D X Y Z - e3 x y z s.Q| ≤ s.F

/-- half-open cells -/
def InB (C : ℤ) (M : ℕ) (X : ℝ) : Prop :=
  (C : ℝ) - 1 ≤ M * X ∧ (M : ℝ) * X ≤ C + 1 ∧ ((M : ℝ) * X < C + 1 ∨ X = 1)

theorem InB.abs {C : ℤ} {M : ℕ} {X : ℝ} (h : InB C M X) : |(M : ℝ) * X - C| ≤ 1 :=
  abs_le.2 ⟨by linarith [h.1], by linarith [h.2.1]⟩

theorem InB.split {C : ℤ} {M : ℕ} {X : ℝ} (h : InB C M X) :
    InB (2 * C + (-1)) (2 * M) X ∨ InB (2 * C + 1) (2 * M) X := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_or_ge ((M : ℝ) * X) C with h | h
  · left; refine ⟨?_, ?_, Or.inl ?_⟩ <;> push_cast <;> linarith
  · right; refine ⟨?_, ?_, h3.imp (fun h => ?_) id⟩ <;> push_cast <;> linarith

theorem ordOK_sound {C C' : ℤ} {M M' : ℕ} (h : ordOK C M C' M' = true) (hM : 0 < M) (hM' : 0 < M')
    {X Y : ℝ} (hX : InB C M X) (hY : InB C' M' Y) (hXY : X ≤ Y) : False := by
  simp only [ordOK, Bool.and_eq_true, nonneg_iff, pos_iff] at h
  have h1 := (Int.cast_le (R := ℝ)).2 h.1
  have h2 := (Int.cast_lt (R := ℝ)).2 h.2
  push_cast at h1 h2
  have k : (0 : ℝ) < M := by exact_mod_cast hM
  have k' : (0 : ℝ) < M' := by exact_mod_cast hM'
  have h3 : ((C : ℝ) - 1) * M' ≤ M * X * M' := mul_le_mul_of_nonneg_right hX.1 k'.le
  have h4 : (M : ℝ) * X * M' ≤ M * Y * M' := by gcongr
  rcases hY.2.2 with h5 | rfl
  · have := mul_lt_mul_of_pos_right h5 k
    nlinarith
  · have := mul_le_mul_of_nonneg_right hY.2.1 k.le
    nlinarith

/-- membership in a contact box -/
def InBx (b : Bx) (X Y Z : ℝ) : Prop :=
  ((b.l0 : ℝ) ≤ 67108864 * X ∧ 67108864 * X ≤ b.h0)
    ∧ ((b.l1 : ℝ) ≤ 67108864 * Y ∧ 67108864 * Y ≤ b.h1)
    ∧ ((b.l2 : ℝ) ≤ 67108864 * Z ∧ 67108864 * Z ≤ b.h2)

theorem inside_sound {C : ℤ} {M : ℕ} {l h : ℤ} (H : inside C M l h = true) (hM : 0 < M) {X : ℝ}
    (hX : InB C M X) : (l : ℝ) ≤ 67108864 * X ∧ 67108864 * X ≤ h := by
  simp only [inside, Bool.and_eq_true, nonneg_iff] at H
  have h1 := (Int.cast_le (R := ℝ)).2 H.1
  have h2 := (Int.cast_le (R := ℝ)).2 H.2
  push_cast at h1 h2
  have k : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · refine le_of_mul_le_mul_right ?_ k; nlinarith [hX.1]
  · refine le_of_mul_le_mul_right ?_ k; nlinarith [hX.2.1]

/-- the state after one bisection -/
noncomputable def childSt (s : St) (ax : ℕ) (σ : ℤ) : St :=
  match ax with
  | 0 => ⟨ax0 σ 2 s.P, s.E + cnt3 (ax0 σ 2 s.P), ax0 σ 2 s.Q, s.F + cnt3 (ax0 σ 2 s.Q),
      2 * s.C0 + σ, s.C1, s.C2, 2 * s.M0, s.M1, s.M2⟩
  | 1 => ⟨ax1 σ 2 s.P, s.E + cnt3 (ax1 σ 2 s.P), ax1 σ 2 s.Q, s.F + cnt3 (ax1 σ 2 s.Q),
      s.C0, 2 * s.C1 + σ, s.C2, s.M0, 2 * s.M1, s.M2⟩
  | _ => ⟨ax2 σ 2 s.P, s.E + cnt3 (ax2 σ 2 s.P), ax2 σ 2 s.Q, s.F + cnt3 (ax2 σ 2 s.Q),
      s.C0, s.C1, 2 * s.C2 + σ, s.M0, s.M1, 2 * s.M2⟩

theorem child_eq (s : St) (ax : ℕ) (σ : ℤ) (f : St → Bool) :
    child s ax σ f = f (childSt s ax σ) := by
  unfold child childSt
  split <;> simp only [mkSt, seqI_eq, seqN_eq]

variable {S D : ℝ → ℝ → ℝ → ℝ} {H : ℝ}

theorem tri {a b c : ℝ} {m n : ℕ} (h1 : |a - b| ≤ m) (h2 : |c - b| ≤ n) :
    |a - c| ≤ ((m + n : ℕ) : ℝ) := by
  push_cast
  rw [abs_sub_comm c b] at h2
  exact (abs_sub_le a b c).trans (add_le_add h1 h2)

theorem Inv.child {s : St} (h : Inv S D H s) (ax : ℕ) {σ : ℤ} (hσ : |(σ : ℝ)| ≤ 1) :
    Inv S D H (childSt s ax σ) := by
  have half : ∀ {t : ℝ}, |t| ≤ 1 → |((σ : ℝ) + t) / 2| ≤ 1 := fun {t} ht => by
    rw [abs_le] at *; constructor <;> linarith [hσ.1, hσ.2, ht.1, ht.2]
  match ax with
  | 0 =>
    refine ⟨Nat.mul_pos two_pos h.h0, h.h1, h.h2, fun x y z X Y Z hx hy hz h0 h1 h2 => ?_⟩
    simp only [childSt] at h0 h1 h2 ⊢
    push_cast at h0
    have hc := h.close ((σ + x) / 2) y z X Y Z (half hx) hy hz (by linarith) h1 h2
    exact ⟨tri hc.1 (ax0_close two_pos hx hy hz (by push_cast; ring) _),
      tri hc.2 (ax0_close two_pos hx hy hz (by push_cast; ring) _)⟩
  | 1 =>
    refine ⟨h.h0, Nat.mul_pos two_pos h.h1, h.h2, fun x y z X Y Z hx hy hz h0 h1 h2 => ?_⟩
    simp only [childSt] at h0 h1 h2 ⊢
    push_cast at h1
    have hc := h.close x ((σ + y) / 2) z X Y Z hx (half hy) hz h0 (by linarith) h2
    exact ⟨tri hc.1 (ax1_close two_pos hx hy hz (by push_cast; ring) _),
      tri hc.2 (ax1_close two_pos hx hy hz (by push_cast; ring) _)⟩
  | _ + 2 =>
    refine ⟨h.h0, h.h1, Nat.mul_pos two_pos h.h2, fun x y z X Y Z hx hy hz h0 h1 h2 => ?_⟩
    simp only [childSt] at h0 h1 h2 ⊢
    push_cast at h2
    have hc := h.close x y ((σ + z) / 2) X Y Z hx hy (half hz) h0 h1 (by linarith)
    exact ⟨tri hc.1 (ax2_close two_pos hx hy hz (by push_cast; ring) _),
      tri hc.2 (ax2_close two_pos hx hy hz (by push_cast; ring) _)⟩

theorem chk_sound (hH : 0 < H) {bs : List Bx}
    (hb : ∀ b ∈ bs, ∀ X Y Z, InBx b X Y Z → X ≤ Y → Y ≤ Z → Z ≤ 1 → 0 ≤ D X Y Z → 0 ≤ S X Y Z)
    (t : Tr) :
    ∀ s, Inv S D H s → chk bs t s = true → ∀ X Y Z, InB s.C0 s.M0 X → InB s.C1 s.M1 Y →
      InB s.C2 s.M2 Z → X ≤ Y → Y ≤ Z → Z ≤ 1 → 0 ≤ D X Y Z → 0 ≤ S X Y Z := by
  induction t with
  | pos =>
    intro s hs h X Y Z hX hY hZ _ _ _ _
    have hc := (hs.close _ _ _ X Y Z hX.abs hY.abs hZ.abs (by ring) (by ring) (by ring)).1
    simp only [chk, nonneg_iff] at h
    have h' := (Int.cast_le (R := ℝ)).2 h
    push_cast [nab_cast, Int.ofNat_eq_natCast] at h'
    have hd := const_close hX.abs hY.abs hZ.abs s.P
    refine nonneg_of_mul_nonneg_right ?_ hH
    linarith [(abs_le.1 hc).1, (abs_le.1 hd).1]
  | out =>
    intro s hs h X Y Z hX hY hZ _ _ _ hD
    have hc := (hs.close _ _ _ X Y Z hX.abs hY.abs hZ.abs (by ring) (by ring) (by ring)).2
    simp only [chk, pos_iff] at h
    have h' := (Int.cast_lt (R := ℝ)).2 h
    have hn : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
    push_cast [nab_cast, hn, Int.ofNat_eq_natCast] at h'
    have hd := const_close hX.abs hY.abs hZ.abs s.Q
    have := mul_nonneg hH.le hD
    linarith [(abs_le.1 hc).2, (abs_le.1 hd).2]
  | ord0 =>
    intro s hs h X Y Z hX hY hZ hXY _ _ _
    exact (ordOK_sound h hs.h0 hs.h1 hX hY hXY).elim
  | ord1 =>
    intro s hs h X Y Z hX hY hZ _ hYZ _ _
    exact (ordOK_sound h hs.h1 hs.h2 hY hZ hYZ).elim
  | con i =>
    intro s hs h X Y Z hX hY hZ h01 h12 h1 hD
    simp only [chk] at h
    split at h
    · exact absurd h (by simp)
    · next b hbi =>
      simp only [conOK, Bool.and_eq_true] at h
      exact hb b (List.mem_of_getElem? hbi) X Y Z ⟨inside_sound h.1 hs.h0 hX,
        inside_sound h.2.1 hs.h1 hY, inside_sound h.2.2 hs.h2 hZ⟩ h01 h12 h1 hD
  | quad X0 X1 X2 d =>
    intro s hs h X Y Z hX hY hZ _ _ _ _
    have hc := (hs.close _ _ _ X Y Z hX.abs hY.abs hZ.abs (by ring) (by ring) (by ring)).1
    exact nonneg_of_mul_nonneg_right (quad_nonneg h hX.abs hY.abs hZ.abs hc) hH
  | mul m0 m1 m2 m3 X0 X1 X2 d =>
    intro s hs h X Y Z hX hY hZ _ _ _ hD
    have hc := hs.close _ _ _ X Y Z hX.abs hY.abs hZ.abs (by ring) (by ring) (by ring)
    simp only [chk, Bool.and_eq_true, nonneg_iff] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := (Int.cast_le (R := ℝ)).2 h1
    push_cast [nab_cast, Int.ofNat_eq_natCast] at h1'
    set x := (s.M0 : ℝ) * X - s.C0
    set y := (s.M1 : ℝ) * Y - s.C1
    set z := (s.M2 : ℝ) * Z - s.C2
    have b1 := neg_abs_le_mul (g := (bm m1 : ℝ)) hX.abs
    have b2 := neg_abs_le_mul (g := (bm m2 : ℝ)) hY.abs
    have b3 := neg_abs_le_mul (g := (bm m3 : ℝ)) hZ.abs
    have b1' := neg_abs_le_mul (g := -(bm m1 : ℝ)) hX.abs
    have b2' := neg_abs_le_mul (g := -(bm m2 : ℝ)) hY.abs
    have b3' := neg_abs_le_mul (g := -(bm m3 : ℝ)) hZ.abs
    rw [abs_neg] at b1' b2' b3'
    set w : ℝ := m0 - bm m1 * x - bm m2 * y - bm m3 * z with hw
    have w0 : 0 ≤ w := by linarith
    have w1 : w ≤ 2 * m0 := by linarith
    have hv : |(1099511627776 * (H * S X Y Z) - w * (H * D X Y Z))
        - e3 x y z (add3 (mul3 1099511627776 s.P)
          (mulLin (Int.neg (Int.ofNat m0)) (bm m1) (bm m2) (bm m3) s.Q))|
        ≤ ((1099511627776 * s.E + 2 * m0 * s.F : ℕ) : ℝ) := by
      have hn : ((Int.neg (Int.ofNat m0) : ℤ) : ℝ) = -(m0 : ℝ) := by
        have : Int.neg (Int.ofNat m0) = -(m0 : ℤ) := rfl
        rw [this]; push_cast; rfl
      rw [e3_add, e3_mul, e3_mulLin, hn]
      push_cast
      have e : (1099511627776 * (H * S X Y Z) - w * (H * D X Y Z)) - (1099511627776 * e3 x y z s.P
          + (-(m0 : ℝ) + bm m1 * x + bm m2 * y + bm m3 * z) * e3 x y z s.Q)
          = 1099511627776 * (H * S X Y Z - e3 x y z s.P) + (-w) * (H * D X Y Z - e3 x y z s.Q) := by
        rw [hw]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1099511627776)]
        exact mul_le_mul_of_nonneg_left hc.1 (by norm_num)
      · rw [abs_mul, abs_neg, abs_of_nonneg w0]
        exact mul_le_mul w1 hc.2 (abs_nonneg _) (by positivity)
    have := quad_nonneg h2 hX.abs hY.abs hZ.abs hv
    have h3 := mul_nonneg w0 (mul_nonneg hH.le hD)
    refine nonneg_of_mul_nonneg_right (a := 1099511627776 * H) ?_ (by positivity)
    linarith
  | sp ax l r ihl ihr =>
    intro s hs h X Y Z hX hY hZ h1 h2 h3 h4
    simp only [chk, Bool.and_eq_true, child_eq] at h
    have il := ihl _ (hs.child ax (by simp)) h.1 X Y Z
    have ir := ihr _ (hs.child ax (by simp)) h.2 X Y Z
    match ax with
    | 0 => exact hX.split.elim (fun k => il k hY hZ h1 h2 h3 h4) fun k => ir k hY hZ h1 h2 h3 h4
    | 1 => exact hY.split.elim (fun k => il hX k hZ h1 h2 h3 h4) fun k => ir hX k hZ h1 h2 h3 h4
    | _ + 2 =>
      exact hZ.split.elim (fun k => il hX hY k h1 h2 h3 h4) fun k => ir hX hY k h1 h2 h3 h4
  | cut n t ih =>
    intro s hs h
    simp only [chk, mkSt, seqI_eq, seqN_eq] at h
    refine ih ⟨keep3 n s.P, s.E + lost3 n s.P, s.Q, s.F, s.C0, s.C1, s.C2, s.M0, s.M1, s.M2⟩
      ⟨hs.h0, hs.h1, hs.h2, fun x y z X Y Z hx hy hz h0 h1 h2 => ?_⟩ h
    have hc := hs.close x y z X Y Z hx hy hz h0 h1 h2
    exact ⟨tri hc.1 (keep3_close hx hy hz n s.P), hc.2⟩

end PFrameR3P7.Chk
