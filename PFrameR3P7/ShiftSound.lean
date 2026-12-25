module

public import PFrameR3P7.DerivSound

/-!
# Soundness of the exact shifts, of the second order test and of exact evaluation
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type} {θ x y z t : ℝ}

theorem pow_cast_succ (M n : ℕ) : ((Nat.pow M (Nat.succ n) : ℕ) : ℝ) = (M : ℝ) ^ (n + 1) := by
  have : Nat.pow M (Nat.succ n) = M ^ (n + 1) := rfl
  rw [this]; push_cast; rfl

theorem fit_iff {n : ℕ} {p : List α} : fit n p = true ↔ p.length ≤ n + 1 := by
  simp only [fit, Nat.ble_eq]

/-! ### Lengths and members -/

section lists
variable {sq : α → List α → List α} {add : α → α → α} {mc : α → α} {sk : ℕ → α → α} {w : α}
  {sb : β → List β → List β} {P : α → Prop} {f : α → β}

theorem smap_len (hs : ∀ x l, sb x l = x :: l) (l : List α) : (smap sb f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [smap_cons, hs, List.length_cons, ih, List.length_cons]
theorem smap_mem (hs : ∀ x l, sb x l = x :: l) {l : List α} {b : β} (h : b ∈ smap sb f l) :
    ∃ a ∈ l, f a = b := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [smap_cons, hs] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨c, hc, e⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, e⟩
theorem ladd_len (hs : ∀ x l, sq x l = x :: l) {n : ℕ} (p q : List α) (hp : p.length ≤ n)
    (hq : q.length ≤ n) : (ladd sq add p q).length ≤ n := by
  induction p generalizing q n with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      rw [ladd_cons_cons, hs, List.length_cons]
      simp only [List.length_cons] at hp hq
      have := ih (n := n - 1) q (by omega) (by omega)
      omega
theorem ladd_mem (hs : ∀ x l, sq x l = x :: l) (ha : ∀ a b, P a → P b → P (add a b))
    (p q : List α) (hp : ∀ a ∈ p, P a) (hq : ∀ a ∈ q, P a) : ∀ a ∈ ladd sq add p q, P a := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      rw [ladd_cons_cons, hs]
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ha _ _ (hp _ List.mem_cons_self) (hq _ List.mem_cons_self)
      · exact ih q (fun a h => hp a (List.mem_cons_of_mem _ h))
          (fun a h => hq a (List.mem_cons_of_mem _ h)) c hc
theorem go_len (hs : ∀ x l, sq x l = x :: l) (a : α) (q : List α) :
    (go sq add mc a q).length = q.length + 1 := by
  induction q generalizing a with
  | nil => rw [go_nil, hs]; rfl
  | cons b q ih => rw [go_cons, hs, List.length_cons, ih, List.length_cons]
theorem go_mem (hs : ∀ x l, sq x l = x :: l) (ha : ∀ a b, P a → P b → P (add a b))
    (hm : ∀ a, P a → P (mc a)) (a : α) (q : List α) (h : P a) (hq : ∀ b ∈ q, P b) :
    ∀ b ∈ go sq add mc a q, P b := by
  induction q generalizing a with
  | nil =>
    rw [go_nil, hs]; intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h
    · cases hb
  | cons c q ih =>
    rw [go_cons, hs]; intro b hb
    have hc := hq c List.mem_cons_self
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha _ _ h (hm _ hc)
    · exact ih c hc (fun a h => hq a (List.mem_cons_of_mem _ h)) b hb
theorem hd_mem (hw : P w) {p : List α} (hp : ∀ a ∈ p, P a) : P (hd w p) := by
  cases p with
  | nil => exact hw
  | cons a p => exact hp a List.mem_cons_self
theorem tl_mem {p : List α} (hp : ∀ a ∈ p, P a) : ∀ a ∈ tl p, P a := by
  cases p with
  | nil => exact hp
  | cons a p => exact fun b hb => hp b (List.mem_cons_of_mem _ hb)
theorem shN_len (hs : ∀ x l, sq x l = x :: l) (M n : ℕ) (p : List α) :
    (shN sq add mc sk w M n p).length ≤ n + 1 := by
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    have : shN sq add mc sk w M (n + 1) p
        = go sq add mc (sk (Nat.pow M (Nat.succ n)) (hd w p)) (shN sq add mc sk w M n (tl p)) := rfl
    rw [this, go_len hs]; exact Nat.succ_le_succ (ih _)
theorem shN_mem (hs : ∀ x l, sq x l = x :: l) (ha : ∀ a b, P a → P b → P (add a b))
    (hm : ∀ a, P a → P (mc a)) (hk : ∀ k a, P a → P (sk k a)) (hw : P w) (M n : ℕ) (p : List α)
    (hp : ∀ a ∈ p, P a) : ∀ b ∈ shN sq add mc sk w M n p, P b := by
  induction n generalizing p with
  | zero =>
    intro b hb
    have hb' : b ∈ [hd w p] := hb
    rw [List.mem_singleton.1 hb']; exact hd_mem hw hp
  | succ n ih => exact go_mem hs ha hm _ _ (hk _ _ (hd_mem hw hp)) (ih _ (tl_mem hp))

theorem lev_shN {e : α → ℝ} {c u : ℝ} {M : ℕ} (hs : ∀ x l, sq x l = x :: l)
    (h : ∀ a b, e (add a b) = e a + e b) (hm : ∀ a, e (mc a) = c * e a)
    (hk : ∀ k a, e (sk k a) = k * e a) (hz : e w = 0) (hu : (M : ℝ) * u = c + t) (n : ℕ) :
    ∀ p : List α, p.length ≤ n + 1 → lev e t (shN sq add mc sk w M n p) = M ^ n * lev e u p := by
  induction n with
  | zero =>
    intro p hp
    have : shN sq add mc sk w M 0 p = [hd w p] := rfl
    rw [this, lev_split hz p]
    have : tl p = [] := by
      rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rfl
      · rfl
      · simp at hp
    rw [this]; simp [lev]
  | succ n ih =>
    intro p hp
    have : shN sq add mc sk w M (n + 1) p
        = go sq add mc (sk (Nat.pow M (Nat.succ n)) (hd w p)) (shN sq add mc sk w M n (tl p)) := rfl
    have hp' : (tl p).length ≤ n + 1 := by
      cases p with
      | nil => simp [tl]
      | cons a l => simpa [tl] using hp
    rw [this, lev_go hs h hm, hk, ih _ hp', pow_cast_succ, lev_split hz p]
    linear_combination -((M : ℝ) ^ n * lev e u (tl p)) * hu

theorem lev_smap_mem (hs : ∀ x l, sb x l = x :: l) {e : α → ℝ} {e' : β → ℝ} {c : ℝ} (l : List α)
    (h : ∀ a ∈ l, e' (f a) = c * e a) : lev e' t (smap sb f l) = c * lev e t l := by
  induction l with
  | nil => simp [smap_nil, lev]
  | cons a l ih =>
    rw [smap_cons, hs]
    simp only [lev]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    ring

theorem derk_len {sk : ℕ → α → α} (hs : ∀ x l, sq x l = x :: l) (l : List α) (k : ℕ) :
    (derk sq sk l k).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [derk_cons, hs, List.length_cons, ih, List.length_cons]
theorem der_len {sk : ℕ → α → α} (hs : ∀ x l, sq x l = x :: l) {n : ℕ} {l : List α}
    (h : l.length ≤ n) : (der sq sk l).length ≤ n := by
  cases l with
  | nil => exact h
  | cons a l => rw [der_cons, derk_len hs]; exact (Nat.le_succ _).trans h
end lists

/-! ### Exact shifts of integer polynomials -/

/-- all lists have length at most seventeen -/
def len2 (q : List (List α)) : Prop := q.length ≤ 17 ∧ ∀ r ∈ q, r.length ≤ 17

theorem fit3_iff {p : List (List (List α))} :
    fit3 16 p = true ↔ p.length ≤ 17 ∧ ∀ q ∈ p, len2 q := by
  simp only [fit3, Bool.and_eq_true, fit_iff, List.all_eq_true, len2]

theorem len1_add (p q : P1) (hp : p.length ≤ 17) (hq : q.length ≤ 17) : (add1 p q).length ≤ 17 :=
  ladd_len consI_eq p q hp hq
theorem len1_mul (c : ℤ) (p : P1) (hp : p.length ≤ 17) : (mul1 c p).length ≤ 17 := by
  rw [mul1, smap_len consI_eq]; exact hp
theorem len2_add (p q : P2) (hp : len2 p) (hq : len2 q) : len2 (add2 p q) :=
  ⟨ladd_len cons_eq p q hp.1 hq.1,
    ladd_mem (P := fun r : P1 => r.length ≤ 17) cons_eq len1_add p q hp.2 hq.2⟩
theorem len2_mul (c : ℤ) (p : P2) (hp : len2 p) : len2 (mul2 c p) := by
  refine ⟨by rw [mul2, smap_len cons_eq]; exact hp.1, fun r hr => ?_⟩
  obtain ⟨a, ha, rfl⟩ := smap_mem cons_eq hr
  exact len1_mul c a (hp.2 a ha)

section shift
variable {C : ℤ} {M : ℕ} {u : ℝ}

theorem e3_sh0 (hu : (M : ℝ) * u = C + x) {p : P3} (hp : p.length ≤ 17) :
    e3 x y z (sh0 C M p) = M ^ 16 * e3 u y z p :=
  lev_shN (e := e2 y z) cons_eq e2_add (e2_mul C) (fun k a => by simp [e2_mul]) rfl hu 16 p hp
theorem e3_sh1 (hu : (M : ℝ) * u = C + y) {p : P3} (hp : ∀ q ∈ p, q.length ≤ 17) :
    e3 x y z (sh1 C M p) = M ^ 16 * e3 x u z p :=
  lev_smap_mem (e := e2 u z) (e' := e2 y z) cons_eq p fun a ha =>
    lev_shN (e := e1 z) cons_eq e1_add (e1_mul C) (fun k a => by simp [e1_mul]) rfl hu 16 a
      (hp a ha)
theorem e3_sh2 (hu : (M : ℝ) * u = C + z) {p : P3} (hp : ∀ q ∈ p, ∀ r ∈ q, r.length ≤ 17) :
    e3 x y z (sh2 C M p) = M ^ 16 * e3 x y u p :=
  lev_smap_mem (e := e2 y u) (e' := e2 y z) cons_eq p fun q hq =>
    lev_smap_mem (e := e1 u) (e' := e1 z) cons_eq q fun a ha =>
      lev_shN (e := fun a : ℤ => (a : ℝ)) consI_eq zadd_cast (zmul_cast C)
        (fun k a => by simp [isk, zmul_cast]) Int.cast_zero hu 16 a (hp q hq a ha)

theorem e3_shift {C0 C1 C2 : ℤ} {M0 M1 M2 : ℕ} {u v w : ℝ} (h0 : (M0 : ℝ) * u = C0 + x)
    (h1 : (M1 : ℝ) * v = C1 + y) (h2 : (M2 : ℝ) * w = C2 + z) {p : P3} (hp : fit3 16 p = true) :
    e3 x y z (sh2 C2 M2 (sh1 C1 M1 (sh0 C0 M0 p)))
      = ((M0 * (M1 * M2) : ℕ) : ℝ) ^ 16 * e3 u v w p := by
  obtain ⟨p1, p2⟩ := fit3_iff.1 hp
  have q2 : ∀ q ∈ sh0 C0 M0 p, len2 q :=
    shN_mem (P := len2) cons_eq len2_add (len2_mul C0) (fun k => len2_mul _)
      ⟨by simp, by simp⟩ M0 16 p p2
  have r2 : ∀ q ∈ sh1 C1 M1 (sh0 C0 M0 p), ∀ r ∈ q, r.length ≤ 17 := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := smap_mem cons_eq hq
    exact shN_mem (P := fun r : P1 => r.length ≤ 17) cons_eq len1_add (len1_mul C1)
      (fun k => len1_mul _) (by simp) M1 16 a (q2 a ha).2
  rw [e3_sh2 h2 r2, e3_sh1 h1 (fun q hq => (q2 q hq).1), e3_sh0 h0 p1]
  push_cast; ring
end shift

/-! ### Second order test -/

theorem fi1_eq (p : P1) (k : P1 → β) : fi1 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fi1 (a :: p) k = fi1 p fun l => seqI a fun y => k (y :: l) := rfl
    rw [this, ih, seqI_eq]
theorem fi2_eq (p : P2) (k : P2 → β) : fi2 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fi2 (a :: p) k = fi2 p fun l => fi1 a fun a' => k (a' :: l) := rfl
    rw [this, ih, fi1_eq]
theorem fi3_eq (p : P3) (k : P3 → β) : fi3 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fi3 (a :: p) k = fi3 p fun l => fi2 a fun a' => k (a' :: l) := rfl
    rw [this, ih, fi2_eq]

/-- constant coefficient -/
def cst (q : P3) : ℤ := hd 0 (hd [] (hd [] q))
/-- radius around the constant coefficient -/
noncomputable def rad (e : ℕ) (q : P3) : ℕ := sa3 q + e - (cst q).natAbs

theorem ent_eq (e : ℕ) (q : P3) (f : ℤ → ℕ → Bool) : ent e q f = f (cst q) (rad e q) := by
  simp only [ent, seqI_eq, seqN_eq]; rfl

theorem ent_close (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) {e : ℕ} {q : P3} {v : ℝ}
    (hv : |v - e3 x y z q| ≤ e) : |v - cst q| ≤ rad e q := by
  have h1 := const_close hx hy hz q
  have h2 : ((cst q).natAbs : ℝ) = |(cst q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : (cst q).natAbs ≤ sa3 q + e := by
    have := (abs_nonneg _).trans h1
    have h4 : ((cst q).natAbs : ℝ) ≤ sa3 q := by rw [h2]; exact sub_nonneg.1 this
    exact (Nat.cast_le.1 h4).trans (Nat.le_add_right _ _)
  rw [rad, Nat.cast_sub h3, h2]
  push_cast
  have h5 := abs_sub_le v (e3 x y z q) (cst q)
  have h6 : |e3 x y z q - (cst q : ℝ)| ≤ sa3 q - |(cst q : ℝ)| := h1
  linarith

theorem two_mul_bound {d r u v : ℝ} (h : |d| ≤ r) : -(r * (u ^ 2 + v ^ 2)) ≤ 2 * d * (u * v) := by
  have h1 : |2 * (u * v)| ≤ u ^ 2 + v ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  have h2 : |d * (2 * (u * v))| ≤ r * (u ^ 2 + v ^ 2) := by
    rw [abs_mul]; exact mul_le_mul h h1 (abs_nonneg _) ((abs_nonneg _).trans h)
  linarith [(abs_le.1 h2).1]

theorem cvx_sound {e : ℕ} {W : P3} (h : cvxOK e W = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : |z| ≤ 1) {b00 b01 b02 b11 b12 b22 : ℝ}
    (h00 : |b00 - e3 x y z (dD0 consI isk (dD0 consI isk W))| ≤ e)
    (h01 : |b01 - e3 x y z (dD1 consI isk (dD0 consI isk W))| ≤ e)
    (h02 : |b02 - e3 x y z (dD2 consI isk (dD0 consI isk W))| ≤ e)
    (h11 : |b11 - e3 x y z (dD1 consI isk (dD1 consI isk W))| ≤ e)
    (h12 : |b12 - e3 x y z (dD2 consI isk (dD1 consI isk W))| ≤ e)
    (h22 : |b22 - e3 x y z (dD2 consI isk (dD2 consI isk W))| ≤ e) (u v w : ℝ) :
    0 ≤ b00 * u ^ 2 + b11 * v ^ 2 + b22 * w ^ 2 + 2 * b01 * (u * v) + 2 * b02 * (u * w)
      + 2 * b12 * (v * w) := by
  simp only [cvxOK, fi3_eq, ent_eq, seqI_eq] at h
  have key := pd_sound h u v w
  have k00 := ent_close hx hy hz h00
  have k01 := ent_close hx hy hz h01
  have k02 := ent_close hx hy hz h02
  have k11 := ent_close hx hy hz h11
  have k12 := ent_close hx hy hz h12
  have k22 := ent_close hx hy hz h22
  push_cast [Int.ofNat_eq_natCast] at key
  have m01 := two_mul_bound (u := u) (v := v) k01
  have m02 := two_mul_bound (u := u) (v := w) k02
  have m12 := two_mul_bound (u := v) (v := w) k12
  have m00 := mul_le_mul_of_nonneg_right (abs_le.1 k00).1 (sq_nonneg u)
  have m11 := mul_le_mul_of_nonneg_right (abs_le.1 k11).1 (sq_nonneg v)
  have m22 := mul_le_mul_of_nonneg_right (abs_le.1 k22).1 (sq_nonneg w)
  linarith

theorem dec_sound {e : ℕ} {W : P3} (h : decOK e W = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : |z| ≤ 1) {b0 b1 b2 : ℝ} (h0 : |b0 - e3 x y z (dD0 consI isk W)| ≤ e)
    (h1 : |b1 - e3 x y z (dD1 consI isk W)| ≤ e) (h2 : |b2 - e3 x y z (dD2 consI isk W)| ≤ e) :
    b0 ≤ 0 ∧ b1 ≤ 0 ∧ b2 ≤ 0 := by
  simp only [decOK, ent_eq, Bool.and_eq_true, nonneg_iff] at h
  have key : ∀ {q : P3} {b : ℝ}, 0 ≤ -cst q - Int.ofNat (rad e q) →
      |b - e3 x y z q| ≤ e → b ≤ 0 := fun {q b} k hb => by
    have k' := (Int.cast_le (R := ℝ)).2 k
    push_cast [Int.ofNat_eq_natCast] at k'
    linarith [(abs_le.1 (ent_close hx hy hz hb)).2]
  exact ⟨key h.1 h0, key h.2.1 h1, key h.2.2 h2⟩

end PFrameR3P7.Chk
