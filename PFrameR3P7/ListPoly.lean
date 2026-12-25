module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import PFrameR3P7.Checker

/-!
# Semantics of the nested-list polynomial operations
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type}

theorem seqI_eq (x : ℤ) (f : ℤ → α) : seqI x f = f x := by
  rcases x with (_ | _) | (_ | _)
  all_goals rfl
theorem sn_eq (m n : ℕ) : sn m n = (m : ℤ) - n := by
  unfold sn
  rcases h : Nat.ble n m with _ | _
  · have h' : ¬ n ≤ m := fun k => by simp [Nat.ble_eq_true_of_le k] at h
    change Int.negSucc ((n - m) - 1) = _
    omega
  · have h' := Nat.le_of_ble_eq_true h
    change ((m - n : ℕ) : ℤ) = _
    omega
theorem nn_eq (k : ℕ) : nn k = -(k : ℤ) := by
  by_cases h : k = 0
  · subst h; rfl
  · have : Nat.beq k 0 = false := by
      cases k with
      | zero => exact absurd rfl h
      | succ n => rfl
    simp only [nn, this, Bool.cond_false, Int.negSucc_eq]
    change -(((k - 1 : ℕ) : ℤ) + 1) = _
    omega
theorem zadd_eq (a b : ℤ) : zadd a b = a + b := by
  rcases a with m | m <;> rcases b with n | n
  · rfl
  · change sn m (n + 1) = _; rw [sn_eq, Int.negSucc_eq]; push_cast; rfl
  · change sn n (m + 1) = _; rw [sn_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
  · rfl
theorem zmul_eq (a b : ℤ) : zmul a b = a * b := by
  rcases a with m | m <;> rcases b with n | n
  · rfl
  · change nn (m * (n + 1)) = _
    rw [nn_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
  · change nn ((m + 1) * n) = _
    rw [nn_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
  · rfl
theorem zadd_cast (a b : ℤ) : ((zadd a b : ℤ) : ℝ) = a + b := by rw [zadd_eq]; push_cast; rfl
theorem zmul_cast (a b : ℤ) : ((zmul a b : ℤ) : ℝ) = a * b := by rw [zmul_eq]; push_cast; rfl
theorem seqN_eq (x : ℕ) (f : ℕ → α) : seqN x f = f x := by cases x <;> rfl
theorem consI_eq (x : ℤ) (l : List ℤ) : consI x l = x :: l := seqI_eq _ _
theorem nonneg_iff {a : ℤ} : nonneg a = true ↔ 0 ≤ a := by cases a <;> simp [nonneg]
theorem pos_iff {a : ℤ} : pos a = true ↔ 0 < a := by
  rcases a with (_ | _) | _ <;> simp [pos]
theorem nab_cast (a : ℤ) : ((nab a : ℤ) : ℝ) = |(a : ℝ)| := by
  have : nab a = |a| := by simp [nab]
  rw [this]; push_cast; rfl
theorem fdiv_eq (n : ℤ) (b : ℕ) (hb : 0 < b) : fdiv n b = n / (b : ℤ) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  cases n <;> rfl

/-- evaluation of a coefficient list -/
def lev (e : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | a :: l => e a + t * lev e t l

section
variable {sq : α → List α → List α} {sb : β → List β → List β} {add : α → α → α} {mc : α → α}
  {sk : ℕ → α → α} {M : ℕ} {e : α → ℝ} {e' : β → ℝ} {t c : ℝ}

theorem lev_smap (hs : ∀ x l, sb x l = x :: l) {f : α → β} (h : ∀ a, e' (f a) = c * e a)
    (l : List α) : lev e' t (smap sb f l) = c * lev e t l := by
  induction l with
  | nil => simp [smap_nil, lev]
  | cons a l ih => simp only [smap_cons, hs, lev, h, ih]; ring

theorem lev_ladd (hs : ∀ x l, sq x l = x :: l) (h : ∀ a b, e (add a b) = e a + e b)
    (p q : List α) : lev e t (ladd sq add p q) = lev e t p + lev e t q := by
  induction p generalizing q with
  | nil => simp [ladd_nil, lev]
  | cons a p ih =>
    cases q with
    | nil => simp [ladd_cons_nil, lev]
    | cons b q => simp only [ladd_cons_cons, hs, lev, h, ih]; ring

theorem lev_go (hs : ∀ x l, sq x l = x :: l) (h : ∀ a b, e (add a b) = e a + e b)
    (hm : ∀ a, e (mc a) = c * e a) (a : α) (q : List α) :
    lev e t (go sq add mc a q) = e a + (c + t) * lev e t q := by
  induction q generalizing a with
  | nil => simp [go_nil, hs, lev]
  | cons b q ih => simp only [go_cons, hs, lev, h, hm, ih]; ring

theorem hor_pos (hM : 0 < M) (p : List α) : 0 < (hor sq add mc sk M p).1 := by
  induction p with
  | nil => simp [hor_nil]
  | cons a p ih => simp only [hor_cons, seqN_eq]; positivity

theorem lev_hor (hs : ∀ x l, sq x l = x :: l) (h : ∀ a b, e (add a b) = e a + e b)
    (hm : ∀ a, e (mc a) = c * e a) (hk : ∀ k a, e (sk k a) = k * e a) {y : ℝ}
    (hy : (M : ℝ) * y = c + t) (p : List α) :
    lev e t (hor sq add mc sk M p).2 * M = (hor sq add mc sk M p).1 * lev e y p := by
  induction p with
  | nil => simp [hor_nil, lev]
  | cons a p ih =>
    simp only [hor_cons, seqN_eq, lev, lev_go hs h hm, hk]
    push_cast
    linear_combination (c + t) * ih - ((hor sq add mc sk M p).1 * lev e y p) * hy

theorem lev_close (hs : ∀ x l, sb x l = x :: l) {f : α → β} {n : β → ℕ} (ht : |t| ≤ 1)
    (h : ∀ a, |e' (f a) - c * e a| ≤ n (f a)) (l : List α) :
    |lev e' t (smap sb f l) - c * lev e t l| ≤ lsum n (smap sb f l) := by
  induction l with
  | nil => simp [smap_nil, lev, lsum_nil]
  | cons a l ih =>
    simp only [smap_cons, hs, lev, lsum_cons]
    push_cast
    calc _ = |(e' (f a) - c * e a) + t * (lev e' t (smap sb f l) - c * lev e t l)| := by ring_nf
      _ ≤ |e' (f a) - c * e a| + |t| * |lev e' t (smap sb f l) - c * lev e t l| := by
        rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := add_le_add (h a) ((mul_le_of_le_one_left (abs_nonneg _) ht).trans ih)

theorem lev_aff (hs : ∀ x l, sq x l = x :: l) (h : ∀ a b, e (add a b) = e a + e b)
    (hm : ∀ a, e (mc a) = c * e a) (hk : ∀ k a, e (sk k a) = k * e a) {dv : ℕ → ℕ → α → α}
    {n : α → ℕ} (hM : 0 < M)
    (hd : ∀ k, 0 < k → ∀ a, |e (dv M k a) - (M / k : ℝ) * e a| ≤ n (dv M k a)) (ht : |t| ≤ 1)
    {y : ℝ} (hy : (M : ℝ) * y = c + t) (p : List α) :
    |lev e t (aff sq add mc sk M dv p) - lev e y p| ≤ lsum n (aff sq add mc sk M dv p) := by
  have hp := hor_pos (sq := sq) (add := add) (mc := mc) (sk := sk) hM p
  have h1 := lev_hor hs h hm hk hy p
  have h2 := lev_close (sb := sq) (e := e) (t := t) hs ht (hd _ hp) (hor sq add mc sk M p).2
  have h3 : (M / (hor sq add mc sk M p).1 : ℝ) * lev e t (hor sq add mc sk M p).2 = lev e y p := by
    have : ((hor sq add mc sk M p).1 : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  rw [h3] at h2
  exact h2

theorem lev_abs {n : α → ℕ} (ht : |t| ≤ 1) (h : ∀ a, |e a| ≤ n a) (l : List α) :
    |lev e t l| ≤ lsum n l := by
  induction l with
  | nil => simp [lev, lsum_nil]
  | cons a l ih =>
    simp only [lev, lsum_cons]
    push_cast
    calc _ ≤ |e a| + |t| * |lev e t l| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := add_le_add (h a) ((mul_le_of_le_one_left (abs_nonneg _) ht).trans ih)

theorem lev_split {z : α} (hz : e z = 0) (l : List α) :
    lev e t l = e (hd z l) + t * lev e t (tl l) := by
  cases l <;> simp [lev, hd, tl, hz]
end

/-- evaluation of polynomials in one, two, three variables -/
def e1 (z : ℝ) : P1 → ℝ := lev (fun a : ℤ => (a : ℝ)) z
def e2 (y z : ℝ) : P2 → ℝ := lev (e1 z) y
def e3 (x y z : ℝ) : P3 → ℝ := lev (e2 y z) x

theorem cons_eq (x : α) (l : List α) : List.cons x l = x :: l := rfl

variable {x y z x' y' z' : ℝ}

theorem e1_add (p q : P1) : e1 z (add1 p q) = e1 z p + e1 z q :=
  lev_ladd consI_eq zadd_cast p q
theorem e2_add (p q : P2) : e2 y z (add2 p q) = e2 y z p + e2 y z q :=
  lev_ladd cons_eq e1_add p q
theorem e3_add (p q : P3) : e3 x y z (add3 p q) = e3 x y z p + e3 x y z q :=
  lev_ladd cons_eq e2_add p q
theorem e1_mul (c : ℤ) (p : P1) : e1 z (mul1 c p) = c * e1 z p :=
  lev_smap consI_eq (zmul_cast c) p
theorem e2_mul (c : ℤ) (p : P2) : e2 y z (mul2 c p) = c * e2 y z p := lev_smap cons_eq (e1_mul c) p
theorem e3_mul (c : ℤ) (p : P3) : e3 x y z (mul3 c p) = c * e3 x y z p :=
  lev_smap cons_eq (e2_mul c) p

theorem idv_close (M k : ℕ) (hk : 0 < k) (a : ℤ) :
    |((idv M k a : ℤ) : ℝ) - (M / k : ℝ) * a| ≤ ((1 : ℕ) : ℝ) := by
  have h1 : idv M k a = ((M : ℤ) * a) / (k : ℤ) := by
    unfold idv; rw [fdiv_eq _ _ hk, zmul_eq]; rfl
  have h2 := Int.emod_add_mul_ediv ((M : ℤ) * a) k
  have h3 := Int.emod_nonneg ((M : ℤ) * a) (b := (k : ℤ)) (by omega)
  have h4 := Int.emod_lt_of_pos ((M : ℤ) * a) (b := (k : ℤ)) (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← h1] at h2
  generalize ((M : ℤ) * a) % k = r at h2 h3 h4
  have h5 : (M : ℝ) * a = r + k * (idv M k a : ℤ) := by exact_mod_cast h2.symm
  have h6 : ((idv M k a : ℤ) : ℝ) - (M / k : ℝ) * a = -(r / k) := by
    field_simp; linarith
  have h7 : (0 : ℝ) ≤ r := by exact_mod_cast h3
  have h8 : (r : ℝ) ≤ k := by exact_mod_cast h4.le
  rw [h6, abs_neg, abs_of_nonneg (by positivity)]
  simpa using (div_le_one hk').2 h8

noncomputable abbrev n1 : P1 → ℕ := lsum fun _ => 1
noncomputable abbrev n2 : P2 → ℕ := lsum n1

theorem dv1_close (hz : |z| ≤ 1) (M k : ℕ) (hk : 0 < k) (p : P1) :
    |e1 z (dv1 M k p) - (M / k : ℝ) * e1 z p| ≤ n1 (dv1 M k p) :=
  lev_close (sb := consI) (e := fun a : ℤ => (a : ℝ)) (e' := fun a : ℤ => (a : ℝ)) (n := fun _ => 1)
    (f := idv M k) (c := (M / k : ℝ)) consI_eq hz (idv_close M k hk) p
theorem dv2_close (hy : |y| ≤ 1) (hz : |z| ≤ 1) (M k : ℕ) (hk : 0 < k) (p : P2) :
    |e2 y z (dv2 M k p) - (M / k : ℝ) * e2 y z p| ≤ n2 (dv2 M k p) :=
  lev_close (sb := List.cons) (e := e1 z) (e' := e1 z) (n := n1) (f := dv1 M k) (c := (M / k : ℝ))
    cons_eq hy (dv1_close hz M k hk) p

theorem aff1_close {C : ℤ} {M : ℕ} (hM : 0 < M) (hz : |z| ≤ 1) (h : (M : ℝ) * z' = C + z) (p : P1) :
    |e1 z (aff1 C M p) - e1 z' p| ≤ n1 (aff1 C M p) :=
  lev_aff (e := fun a : ℤ => (a : ℝ)) (n := fun _ => 1) (dv := idv) (sk := isk) consI_eq
    zadd_cast (zmul_cast C)
    (fun k a => by simp [isk, zmul_cast]) hM (fun k hk a => idv_close M k hk a) hz h p
theorem aff2_close {C : ℤ} {M : ℕ} (hM : 0 < M) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : (M : ℝ) * y' = C + y) (p : P2) :
    |e2 y z (aff2 C M p) - e2 y' z p| ≤ n2 (aff2 C M p) :=
  lev_aff (e := e1 z) (n := n1) (dv := dv1) (sk := fun k => mul1 (Int.ofNat k)) cons_eq e1_add
    (e1_mul C) (fun k a => by simp [e1_mul]) hM
    (fun k hk a => dv1_close hz M k hk a) hy h p

theorem ax0_close {C : ℤ} {M : ℕ} (hM : 0 < M) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : (M : ℝ) * x' = C + x) (p : P3) :
    |e3 x y z (ax0 C M p) - e3 x' y z p| ≤ cnt3 (ax0 C M p) :=
  lev_aff (e := e2 y z) (n := n2) (dv := dv2) (sk := fun k => mul2 (Int.ofNat k)) cons_eq e2_add
    (e2_mul C) (fun k a => by simp [e2_mul]) hM
    (fun k hk a => dv2_close hy hz M k hk a) hx h p
theorem ax1_close {C : ℤ} {M : ℕ} (hM : 0 < M) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : (M : ℝ) * y' = C + y) (p : P3) :
    |e3 x y z (ax1 C M p) - e3 x y' z p| ≤ cnt3 (ax1 C M p) := by
  have := lev_close (sb := List.cons) (c := 1) (e := e2 y' z) cons_eq hx
    (f := aff2 C M) (e' := e2 y z) (n := n2)
    (fun a => by rw [one_mul]; exact aff2_close hM hy hz h a) p
  rw [one_mul] at this
  exact this
theorem ax2_close {C : ℤ} {M : ℕ} (hM : 0 < M) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : (M : ℝ) * z' = C + z) (p : P3) :
    |e3 x y z (ax2 C M p) - e3 x y z' p| ≤ cnt3 (ax2 C M p) := by
  have h1 : ∀ q : P2, |e2 y z (smap List.cons (aff1 C M) q) - 1 * e2 y z' q|
      ≤ n2 (smap List.cons (aff1 C M) q) := fun q =>
    lev_close (sb := List.cons) (c := 1) (e := e1 z') (e' := e1 z) (n := n1) (f := aff1 C M) cons_eq
      hy (fun a => by rw [one_mul]; exact aff1_close hM hz h a) q
  have := lev_close (sb := List.cons) (c := 1) (e := e2 y z') (e' := e2 y z) (n := n2)
    cons_eq hx h1 p
  rw [one_mul] at this
  exact this

theorem e1_cons (a : ℤ) (p : P1) : e1 z (a :: p) = a + z * e1 z p := rfl
theorem e2_cons (a : P1) (p : P2) : e2 y z (a :: p) = e1 z a + y * e2 y z p := rfl
theorem e3_cons (a : P2) (p : P3) : e3 x y z (a :: p) = e2 y z a + x * e3 x y z p := rfl

theorem natAbs_cast (a : ℤ) : |(a : ℝ)| ≤ (a.natAbs : ℕ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
theorem sa1_abs (hz : |z| ≤ 1) (p : P1) : |e1 z p| ≤ sa1 p := lev_abs hz natAbs_cast p
theorem sa2_abs (hy : |y| ≤ 1) (hz : |z| ≤ 1) (p : P2) : |e2 y z p| ≤ sa2 p :=
  lev_abs hy (sa1_abs hz) p
theorem sa3_abs (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (p : P3) : |e3 x y z p| ≤ sa3 p :=
  lev_abs hx (sa2_abs hy hz) p

theorem step_close {a b u v t A B : ℝ} (ht : |t| ≤ 1) (h1 : |a - b| ≤ A) (h2 : |u - v| ≤ B) :
    |(a + t * u) - (b + t * v)| ≤ A + B := by
  calc _ = |(a - b) + t * (u - v)| := by ring_nf
    _ ≤ |a - b| + |t| * |u - v| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ _ := add_le_add h1 ((mul_le_of_le_one_left (abs_nonneg _) ht).trans h2)

theorem keep1_close (hz : |z| ≤ 1) (n : ℕ) (p : P1) : |e1 z (keep1 n p) - e1 z p| ≤ lost1 n p := by
  induction n generalizing p with
  | zero => simpa [keep1, lost1, e1, lev] using sa1_abs hz p
  | succ n ih =>
    cases p with
    | nil => simp [keep1, lost1]
    | cons a p =>
      have := step_close (a := (a : ℝ)) (b := a) (A := 0) hz (by simp) (ih p)
      rw [zero_add] at this
      exact this
theorem keep2_close (hy : |y| ≤ 1) (hz : |z| ≤ 1) (n : ℕ) (p : P2) :
    |e2 y z (keep2 n p) - e2 y z p| ≤ lost2 n p := by
  induction n generalizing p with
  | zero => simpa [keep2, lost2, e2, lev] using sa2_abs hy hz p
  | succ n ih =>
    cases p with
    | nil => simp [keep2, lost2]
    | cons a p =>
      simp only [keep2, lost2, e2_cons, Nat.cast_add]
      exact step_close hy (keep1_close hz (n + 1) a) (ih p)
theorem keep3_close (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (n : ℕ) (p : P3) :
    |e3 x y z (keep3 n p) - e3 x y z p| ≤ lost3 n p := by
  induction n generalizing p with
  | zero => simpa [keep3, lost3, e3, lev] using sa3_abs hx hy hz p
  | succ n ih =>
    cases p with
    | nil => simp [keep3, lost3]
    | cons a p =>
      simp only [keep3, lost3, e3_cons, Nat.cast_add]
      exact step_close hx (keep2_close hy hz (n + 1) a) (ih p)

end PFrameR3P7.Chk
