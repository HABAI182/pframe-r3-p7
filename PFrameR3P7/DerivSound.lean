module

public import PFrameR3P7.SlackSound
public import PFrameR3P7.Hessian
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Formal derivatives of nested coefficient lists
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type}

/-- a strict cons and an integer action together with an evaluation -/
structure Act (sb : α → List α → List α) (sk : ℕ → α → α) (e : α → ℝ) : Prop where
  cons : ∀ x l, sb x l = x :: l
  smul : ∀ k a, e (sk k a) = k * e a

section one
variable {sb : α → List α → List α} {sk : ℕ → α → α} {e : α → ℝ} {t : ℝ}

theorem derk_nil (k : ℕ) : derk sb sk [] k = [] := rfl
theorem derk_cons (a : α) (l : List α) (k : ℕ) :
    derk sb sk (a :: l) k = sb (sk k a) (derk sb sk l (k + 1)) := by
  have : derk sb sk (a :: l) k
      = sb (sk k a) (seqN (Nat.add k 1) fun k' => derk sb sk l k') := rfl
  rw [this, seqN_eq]
theorem der_cons (a : α) (l : List α) : der sb sk (a :: l) = derk sb sk l 1 := rfl

theorem Act.lift (h : Act sb sk e) : Act List.cons (sk1 sb sk) (lev e t) :=
  ⟨fun _ _ => rfl, fun k a => lev_smap h.cons (h.smul k) a⟩

theorem lev_derk (h : Act sb sk e) (l : List α) (k : ℕ) :
    lev e t (derk sb sk l k) = k * lev e t l + t * lev e t (der sb sk l) := by
  induction l generalizing k with
  | nil => simp [derk_nil, der, tl, lev]
  | cons a l ih =>
    rw [derk_cons, h.cons, der_cons, ih 1]
    simp only [lev, h.smul, ih (k + 1)]
    push_cast; ring

/-- the derivative of an evaluation whose coefficients depend on the parameter -/
theorem hasDerivAt_lev {E : ℝ → α → ℝ} {E' : α → ℝ} {u v : ℝ} (h : Act sb sk (E t))
    (hE : ∀ a, HasDerivAt (fun s => E s a) (E' a) t) (l : List α) :
    HasDerivAt (fun s => lev (E s) (u + s * v) l)
      (v * lev (E t) (u + t * v) (der sb sk l) + lev E' (u + t * v) l) t := by
  induction l with
  | nil => simpa [der, tl, derk_nil, lev] using hasDerivAt_const t (0 : ℝ)
  | cons a l ih =>
    have h1 : HasDerivAt (fun s => u + s * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add u
    have h2 := (hE a).add (h1.mul ih)
    refine h2.congr_deriv ?_
    rw [der_cons, lev_derk h]
    simp only [lev]
    push_cast; ring

theorem lev_comp {e' : β → ℝ} (f : α → β) (l : List α) :
    lev e' t (smap List.cons f l) = lev (fun a => e' (f a)) t l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [smap_cons]; simp only [lev, ih]
theorem lev_mulc (c : ℝ) (l : List α) : lev (fun a => c * e a) t l = c * lev e t l := by
  induction l with
  | nil => simp [lev]
  | cons a l ih => simp only [lev, ih]; ring
theorem lev_addf {e' : α → ℝ} (l : List α) :
    lev (fun a => e a + e' a) t l = lev e t l + lev e' t l := by
  induction l with
  | nil => simp [lev]
  | cons a l ih => simp only [lev, ih]; ring
end one

/-! ### Three variables -/

section three
variable {sb : α → List α → List α} {sk : ℕ → α → α} {e : α → ℝ}

/-- evaluation of a polynomial in three variables -/
def l3 (e : α → ℝ) (x y z : ℝ) (p : List (List (List α))) : ℝ := lev (lev (lev e z) y) x p

/-- derivative along a line -/
theorem hasDerivAt_l3 (h : Act sb sk e) (x y z a b c t : ℝ) (p : List (List (List α))) :
    HasDerivAt (fun s => l3 e (x + s * a) (y + s * b) (z + s * c) p)
      (a * l3 e (x + t * a) (y + t * b) (z + t * c) (dD0 sb sk p)
        + b * l3 e (x + t * a) (y + t * b) (z + t * c) (dD1 sb sk p)
        + c * l3 e (x + t * a) (y + t * b) (z + t * c) (dD2 sb sk p)) t := by
  have h1 : ∀ q : List α, HasDerivAt (fun s => lev e (z + s * c) q)
      (c * lev e (z + t * c) (der sb sk q)) t := fun q => by
    have := hasDerivAt_lev (u := z) (v := c) (E := fun _ => e) (E' := fun _ => 0) (t := t) h
      (fun a => hasDerivAt_const t (e a)) q
    refine this.congr_deriv ?_
    have : lev (fun _ : α => (0 : ℝ)) (z + t * c) q = 0 := by
      have := lev_mulc (e := e) (t := z + t * c) 0 q
      simpa using this
    rw [this, add_zero]
  have h2 : ∀ q : List (List α), HasDerivAt (fun s => lev (lev e (z + s * c)) (y + s * b) q)
      (b * lev (lev e (z + t * c)) (y + t * b) (der List.cons (sk1 sb sk) q)
        + c * lev (lev e (z + t * c)) (y + t * b) (smap List.cons (der sb sk) q)) t := fun q => by
    have := hasDerivAt_lev (u := y) (v := b) (E := fun s => lev e (z + s * c)) (t := t)
      (h.lift (t := z + t * c)) h1 q
    refine this.congr_deriv ?_
    rw [lev_mulc, lev_comp]
  have h3 := hasDerivAt_lev (u := x) (v := a) (E := fun s => lev (lev e (z + s * c)) (y + s * b))
    (t := t) ((h.lift (t := z + t * c)).lift (t := y + t * b)) h2 p
  refine h3.congr_deriv ?_
  rw [lev_addf, lev_mulc, lev_mulc]
  simp only [l3, dD0, dD1, dD2, lev_comp]
  ring

theorem smap_derk (h : Act sb sk e) {f : α → β} {sb' : β → List β → List β} {sk' : ℕ → β → β}
    {e' : β → ℝ} {t : ℝ} (h' : Act sb' sk' e') (hf : ∀ k a, e' (f (sk k a)) = k * e' (f a))
    (l : List α) (k : ℕ) :
    lev e' t (smap List.cons f (derk sb sk l k))
      = lev e' t (derk sb' sk' (smap List.cons f l) k) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [derk_cons, h.cons, smap_cons, smap_cons, derk_cons, h'.cons]
    simp only [lev, ih, hf, h'.smul]
theorem smap_der (h : Act sb sk e) {f : α → β} {sb' : β → List β → List β} {sk' : ℕ → β → β}
    {e' : β → ℝ} {t : ℝ} (h' : Act sb' sk' e') (hf : ∀ k a, e' (f (sk k a)) = k * e' (f a))
    (l : List α) :
    lev e' t (smap List.cons f (der sb sk l)) = lev e' t (der sb' sk' (smap List.cons f l)) := by
  cases l with
  | nil => rfl
  | cons a l => exact smap_derk h h' hf l 1

/-- formal derivatives are linear -/
theorem der_smul (h : Act sb sk e) {t : ℝ} (k : ℕ) (l : List α) :
    lev e t (der sb sk (sk1 sb sk k l)) = k * lev e t (der sb sk l) := by
  have key : ∀ (l : List α) (j : ℕ),
      lev e t (derk sb sk (smap sb (sk k) l) j) = k * lev e t (derk sb sk l j) := by
    intro l
    induction l with
    | nil => intro j; simp [smap_nil, derk_nil, lev]
    | cons a l ih =>
      intro j
      rw [smap_cons, h.cons, derk_cons, derk_cons, h.cons, h.cons]
      simp only [lev, ih, h.smul]; ring
  cases l with
  | nil => simp [sk1, smap_nil, der, tl, derk_nil, lev]
  | cons a l =>
    have : der sb sk (sk1 sb sk k (a :: l)) = derk sb sk (smap sb (sk k) l) 1 := by
      unfold sk1; rw [smap_cons, h.cons]; rfl
    rw [this, key]; rfl

variable {x y z : ℝ}

theorem dD_comm01 (h : Act sb sk e) (p : List (List (List α))) :
    l3 e x y z (dD1 sb sk (dD0 sb sk p)) = l3 e x y z (dD0 sb sk (dD1 sb sk p)) :=
  smap_der (t := x) ((h.lift (t := z)).lift (t := y)) ((h.lift (t := z)).lift (t := y))
    (der_smul (h.lift (t := z))) p
theorem dD_comm02 (h : Act sb sk e) (p : List (List (List α))) :
    l3 e x y z (dD2 sb sk (dD0 sb sk p)) = l3 e x y z (dD0 sb sk (dD2 sb sk p)) :=
  smap_der (t := x) ((h.lift (t := z)).lift (t := y)) ((h.lift (t := z)).lift (t := y))
    (fun k a => by
    rw [lev_comp]
    unfold sk1
    rw [lev_comp, lev_comp, ← lev_mulc]
    have : ∀ q : List α, lev e z (der sb sk (smap sb (sk k) q)) = k * lev e z (der sb sk q) :=
      der_smul h k
    simp only [this]) p
theorem dD_comm12 (h : Act sb sk e) (p : List (List (List α))) :
    l3 e x y z (dD2 sb sk (dD1 sb sk p)) = l3 e x y z (dD1 sb sk (dD2 sb sk p)) := by
  unfold l3 dD1 dD2
  rw [lev_comp, lev_comp, lev_comp, lev_comp]
  congr 1
  funext q
  exact smap_der (h.lift (t := z)) (h.lift (t := z)) (der_smul h) q
end three

/-! ### Derivatives of nearby polynomials -/

section near
variable {sb : α → List α → List α} {sk : ℕ → α → α} {e : α → ℝ} {sb' : β → List β → List β}
  {sk' : ℕ → β → β} {e' : β → ℝ} {za : α} {wb : β} {f : α → β → Bool} {c d B t : ℝ}

/-- iterated formal derivative -/
noncomputable def dit (sb : α → List α → List α) (sk : ℕ → α → α) : ℕ → List α → List α
  | 0, p => p
  | m + 1, p => der sb sk (dit sb sk m p)

theorem dit_smul (h : Act sb sk e) (m k : ℕ) (l : List α) :
    lev e t (dit sb sk m (sk1 sb sk k l)) = k * lev e t (dit sb sk m l) := by
  have key : ∀ m, ∃ l', dit sb sk m (sk1 sb sk k l) = l' ∧ l'.map e
      = (dit sb sk m l).map fun a => k * e a := by
    have hd : ∀ (l l' : List α) (j : ℕ), l'.map e = (l.map fun a => k * e a) →
        (derk sb sk l' j).map e = (derk sb sk l j).map fun a => k * e a := by
      intro l
      induction l with
      | nil =>
        intro l' j hl
        cases l' with
        | nil => rfl
        | cons a l' => simp at hl
      | cons a l ih =>
        intro l' j hl
        cases l' with
        | nil => simp at hl
        | cons a' l' =>
          simp only [List.map_cons, List.cons.injEq] at hl
          rw [derk_cons, derk_cons, h.cons, h.cons, List.map_cons, List.map_cons, ih _ _ hl.2]
          simp only [h.smul, hl.1, List.cons.injEq, and_true]; ring
    intro m
    induction m with
    | zero =>
      refine ⟨_, rfl, ?_⟩
      unfold sk1 dit
      induction l with
      | nil => rfl
      | cons a l ih => rw [smap_cons, h.cons, List.map_cons, List.map_cons, ih, h.smul]
    | succ m ih =>
      obtain ⟨l', h1, h2⟩ := ih
      refine ⟨_, rfl, ?_⟩
      simp only [dit, h1, der]
      refine hd _ _ 1 ?_
      generalize dit sb sk m l = q at h2
      cases l' <;> cases q <;> simp_all [tl]
  obtain ⟨l', h1, h2⟩ := key m
  rw [h1]
  have lm : ∀ l : List α, lev e t l = lev id t (l.map e) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [lev, List.map_cons, ih, id]
  have lm' : ∀ l : List α, lev (fun a => k * e a) t l
      = lev id t (l.map fun a => k * e a) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [lev, List.map_cons, ih, id]
  rw [lm, h2, ← lm', lev_mulc]

theorem lev_split' (h : Act sb sk e) (hz : e za = 0) (l : List α) (k : ℕ) :
    lev e t (derk sb sk l k) = k * e (hd za l) + t * lev e t (derk sb sk (tl l) (k + 1)) := by
  cases l with
  | nil => simp [derk_nil, lev, hd, tl, hz]
  | cons a l => rw [derk_cons, h.cons]; simp only [lev, h.smul]; rfl
theorem lev_split2 (h : Act sb sk e) (hz : e za = 0) (l : List α) (j k : ℕ) :
    lev e t (derk sb sk (derk sb sk l k) j) = j * (k * e (hd za l))
      + t * lev e t (derk sb sk (derk sb sk (tl l) (k + 1)) (j + 1)) := by
  cases l with
  | nil => simp [derk_nil, lev, hd, tl, hz]
  | cons a l =>
    rw [derk_cons, h.cons, derk_cons, h.cons]; simp only [lev, h.smul]; rfl

theorem nearN_tl {n : ℕ} {p : List α} {q : List β} (h : nearN za wb f (n + 1) p q = true) :
    nearN za wb f n (tl p) (tl q) = true := by
  have h' : (f (hd za p) (hd wb q) && nearN za wb f n (tl p) (tl q)) = true := h
  simp only [Bool.and_eq_true] at h'
  exact h'.2

theorem near_derk (h : Act sb sk e) (h' : Act sb' sk' e') (hz : e za = 0) (hw : e' wb = 0)
    (hf : ∀ a b, f a b = true → |c * e a - d * e' b| ≤ B) (ht : |t| ≤ 1) (n : ℕ) :
    ∀ p q k, nearN za wb f n p q = true → n + k ≤ 17 →
      |c * lev e t (derk sb sk p k) - d * lev e' t (derk sb' sk' q k)| ≤ n * (17 * B) := by
  induction n with
  | zero =>
    intro p q k h1 _
    have h2 : (p.isEmpty && q.isEmpty) = true := h1
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h2
    simp [h2.1, h2.2, lev, derk_nil]
  | succ n ih =>
    intro p q k h1 hk
    have h2 : (f (hd za p) (hd wb q) && nearN za wb f n (tl p) (tl q)) = true := h1
    simp only [Bool.and_eq_true] at h2
    have hk' : (k : ℝ) ≤ 17 := by exact_mod_cast (by omega : k ≤ 17)
    have a1 : |c * (k * e (hd za p)) - d * (k * e' (hd wb q))| ≤ 17 * B := by
      have : c * (k * e (hd za p)) - d * (k * e' (hd wb q))
          = k * (c * e (hd za p) - d * e' (hd wb q)) := by ring
      rw [this, abs_mul, Nat.abs_cast]
      exact mul_le_mul hk' (hf _ _ h2.1) (abs_nonneg _) (by norm_num)
    have := step_close ht a1 (ih _ _ (k + 1) h2.2 (by omega))
    rw [lev_split' h hz, lev_split' h' hw]
    push_cast
    calc _ = |(c * (k * e (hd za p)) + t * (c * lev e t (derk sb sk (tl p) (k + 1))))
          - (d * (k * e' (hd wb q)) + t * (d * lev e' t (derk sb' sk' (tl q) (k + 1))))| := by
          ring_nf
      _ ≤ _ := this.trans (by linarith)

theorem near_derk2 (h : Act sb sk e) (h' : Act sb' sk' e') (hz : e za = 0) (hw : e' wb = 0)
    (hf : ∀ a b, f a b = true → |c * e a - d * e' b| ≤ B) (ht : |t| ≤ 1) (n : ℕ) :
    ∀ p q j k, nearN za wb f n p q = true → n + k ≤ 17 → n + j ≤ 17 →
      |c * lev e t (derk sb sk (derk sb sk p k) j)
        - d * lev e' t (derk sb' sk' (derk sb' sk' q k) j)| ≤ n * (289 * B) := by
  induction n with
  | zero =>
    intro p q j k h1 _ _
    have h2 : (p.isEmpty && q.isEmpty) = true := h1
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h2
    simp [h2.1, h2.2, lev, derk_nil]
  | succ n ih =>
    intro p q j k h1 hk hj
    have h2 : (f (hd za p) (hd wb q) && nearN za wb f n (tl p) (tl q)) = true := h1
    simp only [Bool.and_eq_true] at h2
    have hk' : (k : ℝ) ≤ 17 := by exact_mod_cast (by omega : k ≤ 17)
    have hj' : (j : ℝ) ≤ 17 := by exact_mod_cast (by omega : j ≤ 17)
    have a1 : |c * (j * (k * e (hd za p))) - d * (j * (k * e' (hd wb q)))| ≤ 289 * B := by
      have : c * (j * (k * e (hd za p))) - d * (j * (k * e' (hd wb q)))
          = (j * k) * (c * e (hd za p) - d * e' (hd wb q)) := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j * k)]
      refine mul_le_mul ?_ (hf _ _ h2.1) (abs_nonneg _) (by norm_num)
      calc (j * k : ℝ) ≤ 17 * 17 := mul_le_mul hj' hk' (Nat.cast_nonneg _) (by norm_num)
        _ = 289 := by norm_num
    have := step_close ht a1 (ih _ _ (j + 1) (k + 1) h2.2 (by omega) (by omega))
    rw [lev_split2 h hz, lev_split2 h' hw]
    push_cast
    calc _ = |(c * (j * (k * e (hd za p)))
            + t * (c * lev e t (derk sb sk (derk sb sk (tl p) (k + 1)) (j + 1))))
          - (d * (j * (k * e' (hd wb q)))
            + t * (d * lev e' t (derk sb' sk' (derk sb' sk' (tl q) (k + 1)) (j + 1))))| := by
          ring_nf
      _ ≤ _ := this.trans (by linarith)

/-- closeness of iterated derivatives of order at most two -/
theorem near_dit (h : Act sb sk e) (h' : Act sb' sk' e') (hz : e za = 0) (hw : e' wb = 0)
    (hB : 0 ≤ B) (hf : ∀ a b, f a b = true → |c * e a - d * e' b| ≤ B) (ht : |t| ≤ 1) {m : ℕ}
    (hm : m ≤ 2) (p : List α) (q : List β) (hn : nearN za wb f 17 p q = true) :
    |c * lev e t (dit sb sk m p) - d * lev e' t (dit sb' sk' m q)| ≤ 17 * (17 ^ m * B) := by
  match m, hm with
  | 0, _ => simpa [dit] using nearN_sound hz hw hf ht 17 p q hn
  | 1, _ =>
    have := near_derk h h' hz hw hf ht 16 (tl p) (tl q) 1 (nearN_tl hn) (by norm_num)
    refine this.trans ?_
    push_cast; nlinarith
  | 2, _ =>
    have e2 : ∀ {γ : Type} (sb : γ → List γ → List γ) (sk : ℕ → γ → γ) (hc : ∀ x l, sb x l = x :: l)
        (p : List γ), dit sb sk 2 p = derk sb sk (derk sb sk (tl (tl p)) 2) 1 := by
      intro γ sb sk hc p
      rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rfl
      · rfl
      · change derk sb sk (tl (derk sb sk (b :: l) 1)) 1 = _
        rw [derk_cons, hc]; rfl
    rw [e2 sb sk h.cons, e2 sb' sk' h'.cons]
    have := near_derk2 h h' hz hw hf ht 15 (tl (tl p)) (tl (tl q)) 1 2
      (nearN_tl (nearN_tl hn)) (by norm_num) (by norm_num)
    refine this.trans ?_
    push_cast; nlinarith

/-- evaluation of the mixed derivative of order `(i, j, k)` -/
noncomputable def l3d (sb : α → List α → List α) (sk : ℕ → α → α) (e : α → ℝ) (i j k : ℕ)
    (x y z : ℝ) (p : List (List (List α))) : ℝ :=
  lev (fun a => lev (fun b => lev e z (dit sb sk k b)) y (dit List.cons (sk1 sb sk) j a)) x
    (dit List.cons (sk1 List.cons (sk1 sb sk)) i p)

theorem dit_nil (m : ℕ) : dit sb sk m [] = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dit, ih]; rfl
theorem Act.dlift (h : Act sb sk e) (m : ℕ) :
    Act List.cons (sk1 sb sk) (fun b => lev e t (dit sb sk m b)) :=
  ⟨fun _ _ => rfl, fun k a => dit_smul h m k a⟩

theorem near_l3d (h : Act sb sk e) (h' : Act sb' sk' e') (hz : e za = 0) (hw : e' wb = 0)
    (hB : 0 ≤ B) (hf : ∀ a b, f a b = true → |c * e a - d * e' b| ≤ B) {x y z : ℝ} (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (hz1 : |z| ≤ 1) {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
    (p : List (List (List α))) (q : List (List (List β)))
    (hn : nearN [] [] (nearN [] [] (nearN za wb f 17) 17) 17 p q = true) :
    |c * l3d sb sk e i j k x y z p - d * l3d sb' sk' e' i j k x y z q|
      ≤ 17 * (17 ^ i * (17 * (17 ^ j * (17 * (17 ^ k * B))))) := by
  have h1 := fun a b => near_dit h h' hz hw hB hf hz1 hk a b
  have h2 := fun a b => near_dit (za := []) (wb := []) (e := fun b => lev e z (dit sb sk k b))
    (e' := fun b => lev e' z (dit sb' sk' k b)) (h.dlift k) (h'.dlift k)
    (by simp only [dit_nil]; rfl) (by simp only [dit_nil]; rfl) (by positivity) h1 hy hj a b
  exact near_dit (za := []) (wb := []) (e := fun a => lev (fun b => lev e z (dit sb sk k b)) y
      (dit List.cons (sk1 sb sk) j a))
    (e' := fun a => lev (fun b => lev e' z (dit sb' sk' k b)) y
      (dit List.cons (sk1 sb' sk') j a)) ((h.dlift k).dlift j) ((h'.dlift k).dlift j)
    (by simp only [dit_nil]; rfl) (by simp only [dit_nil]; rfl) (by positivity) h2 hx hi p q hn

theorem l3d_0 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD0 sb sk p) = l3d sb sk e 1 0 0 x y z p := rfl
theorem l3d_1 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD1 sb sk p) = l3d sb sk e 0 1 0 x y z p := by
  simp only [l3, dD1, lev_comp]; rfl
theorem l3d_2 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD2 sb sk p) = l3d sb sk e 0 0 1 x y z p := by
  simp only [l3, dD2, lev_comp]; rfl
theorem l3d_00 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD0 sb sk (dD0 sb sk p)) = l3d sb sk e 2 0 0 x y z p := rfl
theorem l3d_01 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD1 sb sk (dD0 sb sk p)) = l3d sb sk e 1 1 0 x y z p := by
  simp only [l3, dD1, lev_comp]; rfl
theorem l3d_02 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD2 sb sk (dD0 sb sk p)) = l3d sb sk e 1 0 1 x y z p := by
  simp only [l3, dD2, lev_comp]; rfl
theorem l3d_11 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD1 sb sk (dD1 sb sk p)) = l3d sb sk e 0 2 0 x y z p := by
  simp only [l3, dD1, lev_comp]; rfl
theorem l3d_12 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD2 sb sk (dD1 sb sk p)) = l3d sb sk e 0 1 1 x y z p := by
  simp only [l3, dD1, dD2, lev_comp]; rfl
theorem l3d_22 (x y z : ℝ) (p : List (List (List α))) :
    l3 e x y z (dD2 sb sk (dD2 sb sk p)) = l3d sb sk e 0 0 2 x y z p := by
  simp only [l3, dD2, lev_comp]; rfl
end near

end PFrameR3P7.Chk
