module

public import PFrameR3P7.ShiftSound

/-!
# Exact values and gradients at the contacts
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type} {θ x y z t : ℝ}

theorem actZ : Act zcons qk (ez θ) := ⟨zcons_eq, fun k a => by simp [qk, ez_sc]⟩
theorem actI : Act consI isk (fun a : ℤ => (a : ℝ)) :=
  ⟨consI_eq, fun k a => by simp [isk, zmul_cast]⟩

theorem f3_eq_l3 (p : Q3) : f3 θ x y z p = l3 (ez θ) x y z p := rfl
theorem e3_eq_l3 (p : P3) : e3 x y z p = l3 (fun a : ℤ => (a : ℝ)) x y z p := rfl

/-! ### First-order derivatives -/

section firstOrder
variable {sb : α → List α → List α} {sk : ℕ → α → α} {e : α → ℝ}

theorem hasDerivAt_fst (h : Act sb sk e) (l : List α) :
    HasDerivAt (fun s => lev e s l) (lev e t (der sb sk l)) t := by
  have h1 : lev (fun _ : α => (0 : ℝ)) t l = 0 := by simpa using lev_mulc (e := e) (t := t) 0 l
  have := hasDerivAt_lev (u := 0) (v := 1) (E := fun _ => e) (E' := fun _ => 0) (t := t) h
    (fun a => hasDerivAt_const t (e a)) l
  simpa [h1] using this
theorem hasDerivAt_snd (h : Act sb sk e) (l : List (List α)) :
    HasDerivAt (fun s => lev (lev e s) x l) (lev (lev e t) x (smap List.cons (der sb sk) l)) t := by
  induction l with
  | nil => exact hasDerivAt_const t (0 : ℝ)
  | cons a l ih => exact (hasDerivAt_fst h a).add (ih.const_mul x)
theorem hasDerivAt_x (h : Act sb sk e) (p : List (List (List α))) :
    HasDerivAt (fun s => l3 e s y z p) (l3 e x y z (dD0 sb sk p)) x := by
  simpa using hasDerivAt_l3 h 0 y z 1 0 0 x p
theorem hasDerivAt_y (h : Act sb sk e) (p : List (List (List α))) :
    HasDerivAt (fun s => l3 e x s z p) (l3 e x y z (dD1 sb sk p)) y := by
  simpa using hasDerivAt_l3 h x 0 z 0 1 0 y p
theorem hasDerivAt_z (h : Act sb sk e) (p : List (List (List α))) :
    HasDerivAt (fun s => l3 e x y s p) (l3 e x y z (dD2 sb sk p)) z := by
  simpa using hasDerivAt_l3 h x y 0 0 0 1 z p
end firstOrder

/-! ### Exact evaluation -/

theorem ez_evN (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) {C : Zr} {M : ℕ} {u : ℝ}
    (hu : (M : ℝ) * u = ez θ C) (n : ℕ) :
    ∀ p : Q1, p.length ≤ n + 1 → ez θ (evN C M n p) = M ^ n * f1 θ u p := by
  induction n with
  | zero =>
    intro p hp
    rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [evN, hd, ez_z0, f1, lev]
    · simp [evN, hd, f1, lev]
    · simp at hp
  | succ n ih =>
    intro p hp
    cases p with
    | nil =>
      have : evN C M (n + 1) [] = z0 := rfl
      rw [this, ez_z0]; simp [f1, lev]
    | cons a p =>
      have : evN C M (n + 1) (a :: p) = zf (evN C M n p) fun y =>
        zradd (zrsc (.ofNat (Nat.pow M (Nat.succ n))) a) (zrmul C y) := rfl
      have h2 : f1 θ u (a :: p) = ez θ a + u * f1 θ u p := rfl
      rw [this, zf_eq, ez_add, ez_sc, ez_mul h, ih p (Nat.le_of_succ_le_succ hp), h2,
        Int.ofNat_eq_natCast, Int.cast_natCast, pow_cast_succ]
      linear_combination -((M : ℝ) ^ n * f1 θ u p) * hu

section
variable {C : Zr} {M : ℕ} {u : ℝ}
theorem f1_ev1 (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (hu : (M : ℝ) * u = ez θ C) {p : Q2}
    (hp : ∀ r ∈ p, r.length ≤ 17) : f1 θ t (ev1 C M p) = M ^ 16 * f2 θ t u p :=
  lev_smap_mem (e := f1 θ u) (e' := ez θ) zcons_eq p fun a ha => ez_evN h hu 16 a (hp a ha)
theorem f2_ev2 (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (hu : (M : ℝ) * u = ez θ C) {p : Q3}
    (hp : ∀ q ∈ p, ∀ r ∈ q, r.length ≤ 17) : f2 θ x y (ev2 C M p) = M ^ 16 * f3 θ x y u p :=
  lev_smap_mem (e := f2 θ y u) (e' := f1 θ y) cons_eq p fun a ha => f1_ev1 h hu (hp a ha)
end

/-- the scaled values of a polynomial and of its gradient -/
structure IsVal (θ : ℝ) (S : Q3) (K u0 u1 u2 : ℝ) (s : Val) : Prop where
  v : ez θ s.v = K * f3 θ u0 u1 u2 S
  g0 : ez θ s.g0 = K * f3 θ u0 u1 u2 (dD0 zcons qk S)
  g1 : ez θ s.g1 = K * f3 θ u0 u1 u2 (dD1 zcons qk S)
  g2 : ez θ s.g2 = K * f3 θ u0 u1 u2 (dD2 zcons qk S)

theorem valC_sound (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) {S : Q3} (hS : fit3 16 S = true)
    {c : Ct} {u0 u1 u2 : ℝ} (h0 : (c.D0 : ℝ) * u0 = ez θ c.X0) (h1 : (c.D1 : ℝ) * u1 = ez θ c.X1)
    (h2 : (c.D2 : ℝ) * u2 = ez θ c.X2) : ∃ s, IsVal θ S (((c.D0 * (c.D1 * c.D2) : ℕ) : ℝ) ^ 16)
      u0 u1 u2 s ∧ ∀ f : Val → Bool,
        valC c (ev2 c.X2 c.D2 S) (ev2 c.X2 c.D2 (dD2 zcons qk S)) f = f s := by
  obtain ⟨p1, p2⟩ := fit3_iff.1 hS
  have p3 : ∀ q ∈ S, ∀ r ∈ q, r.length ≤ 17 := fun q hq => (p2 q hq).2
  have p3' : ∀ q ∈ dD2 zcons qk S, ∀ r ∈ q, r.length ≤ 17 := by
    intro q hq r hr
    obtain ⟨a, ha, rfl⟩ := smap_mem cons_eq hq
    obtain ⟨b, hb, rfl⟩ := smap_mem cons_eq hr
    exact der_len zcons_eq (p3 a ha b hb)
  have l1 : (dD2 zcons qk S).length ≤ 17 := by rw [dD2, smap_len cons_eq]; exact p1
  have l2 : ∀ q ∈ dD2 zcons qk S, q.length ≤ 17 := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := smap_mem cons_eq hq
    rw [smap_len cons_eq]; exact (p2 a ha).1
  have r1 : ∀ T : Q3, (∀ q ∈ T, q.length ≤ 17) → ∀ r ∈ ev2 c.X2 c.D2 T, r.length ≤ 17 := by
    intro T hT r hr
    obtain ⟨a, ha, rfl⟩ := smap_mem cons_eq hr
    rw [ev1, smap_len zcons_eq]; exact hT a ha
  have len : ∀ T : Q3, T.length ≤ 17 → (ev1 c.X1 c.D1 (ev2 c.X2 c.D2 T)).length ≤ 17 := by
    intro T hT; rw [ev1, smap_len zcons_eq, ev2, smap_len cons_eq]; exact hT
  have rZ := r1 S fun q hq => (p2 q hq).1
  have rZ1 : ∀ r ∈ smap List.cons (der zcons qk) (ev2 c.X2 c.D2 S), r.length ≤ 17 := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := smap_mem cons_eq hr
    exact der_len zcons_eq (rZ a ha)
  have eY : ∀ s, f1 θ s (ev1 c.X1 c.D1 (ev2 c.X2 c.D2 S))
      = (c.D1 : ℝ) ^ 16 * ((c.D2 : ℝ) ^ 16 * f3 θ s u1 u2 S) := fun s => by
    rw [f1_ev1 h h1 rZ, f2_ev2 h h2 p3]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun f => by simp only [valC, fr1_eq, zf_eq]; rfl⟩
  · rw [ez_evN h h0 16 _ (len S p1), eY]; push_cast; ring
  · rw [ez_evN h h0 16 _ (der_len zcons_eq (len S p1))]
    have a := hasDerivAt_fst (t := u0) (actZ (θ := θ)) (ev1 c.X1 c.D1 (ev2 c.X2 c.D2 S))
    have b := ((hasDerivAt_x (x := u0) (y := u1) (z := u2) (actZ (θ := θ)) S).const_mul
      ((c.D2 : ℝ) ^ 16)).const_mul ((c.D1 : ℝ) ^ 16)
    have e := a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall eY))
    have e' : f1 θ u0 (der zcons qk (ev1 c.X1 c.D1 (ev2 c.X2 c.D2 S)))
      = (c.D1 : ℝ) ^ 16 * ((c.D2 : ℝ) ^ 16 * f3 θ u0 u1 u2 (dD0 zcons qk S)) := e
    rw [e']; push_cast; ring
  · have l : (ev1 c.X1 c.D1 (smap List.cons (der zcons qk) (ev2 c.X2 c.D2 S))).length ≤ 17 := by
      rw [ev1, smap_len zcons_eq, smap_len cons_eq, ev2, smap_len cons_eq]; exact p1
    rw [ez_evN h h0 16 _ l, f1_ev1 h h1 rZ1]
    have a := hasDerivAt_snd (t := u1) (x := u0) (actZ (θ := θ)) (ev2 c.X2 c.D2 S)
    have b := (hasDerivAt_y (x := u0) (y := u1) (z := u2) (actZ (θ := θ)) S).const_mul
      ((c.D2 : ℝ) ^ 16)
    have e := a.unique (b.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => f2_ev2 h h2 p3))
    have e' : f2 θ u0 u1 (smap List.cons (der zcons qk) (ev2 c.X2 c.D2 S))
      = (c.D2 : ℝ) ^ 16 * f3 θ u0 u1 u2 (dD1 zcons qk S) := e
    rw [e']; push_cast; ring
  · rw [ez_evN h h0 16 _ (len _ l1), f1_ev1 h h1 (r1 _ l2), f2_ev2 h h2 p3']; push_cast; ring

/-! ### The Gram determinant -/

/-- the Gram determinant -/
def gd (σ x y z : ℝ) : ℝ := 1 + 2 * σ * (x * y * z) - x ^ 2 - y ^ 2 - z ^ 2

theorem Di_0 (neg : Bool) : dD0 consI isk (Di neg)
    = [[[], [0, bif neg then -2 else 2]], [[-2]]] := by cases neg <;> decide +kernel
theorem Di_1 (neg : Bool) : dD1 consI isk (Di neg)
    = [[[], [-2]], [[0, bif neg then -2 else 2]], []] := by cases neg <;> decide +kernel
theorem Di_2 (neg : Bool) : dD2 consI isk (Di neg)
    = [[[0, -2], [], []], [[], [bif neg then -2 else 2]], [[]]] := by
  cases neg <;> decide +kernel

theorem e3_Di (neg : Bool) : e3 x y z (Di neg) = gd (sgn neg) x y z := by
  cases neg <;> simp [Di, e3, e2, e1, lev, gd, sgn] <;> ring
theorem e3_Di0 (neg : Bool) :
    e3 x y z (dD0 consI isk (Di neg)) = 2 * sgn neg * (y * z) - 2 * x := by
  rw [Di_0]; cases neg <;> simp [e3, e2, e1, lev, sgn] <;> ring
theorem e3_Di1 (neg : Bool) :
    e3 x y z (dD1 consI isk (Di neg)) = 2 * sgn neg * (x * z) - 2 * y := by
  rw [Di_1]; cases neg <;> simp [e3, e2, e1, lev, sgn] <;> ring
theorem e3_Di2 (neg : Bool) :
    e3 x y z (dD2 consI isk (Di neg)) = 2 * sgn neg * (x * y) - 2 * z := by
  rw [Di_2]; cases neg <;> simp [e3, e2, e1, lev, sgn] <;> ring

theorem f3_lft (p : P3) : f3 θ x y z (lft p) = e3 x y z p := by
  have h1 := fun q : P1 => lev_smap (t := z) (sb := List.cons) (c := 1) (e := fun a : ℤ => (a : ℝ))
    (e' := ez θ) (f := fun x => (⟨x, 0, 0, 0⟩ : Zr)) cons_eq (fun a => by rw [ez_int, one_mul]) q
  have h2 := fun q : P2 => lev_smap (t := y) (sb := List.cons) (c := 1) (e := e1 z)
    (e' := f1 θ z) cons_eq h1 q
  have h3 := lev_smap (t := x) (sb := List.cons) (c := 1) (e := e2 y z)
    (e' := f2 θ y z) cons_eq h2 p
  rw [one_mul] at h3
  exact h3
theorem f3_lft0 (p : P3) : f3 θ x y z (dD0 zcons qk (lft p)) = e3 x y z (dD0 consI isk p) :=
  (hasDerivAt_x (actZ (θ := θ)) (lft p)).unique ((hasDerivAt_x actI p).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => f3_lft p))
theorem f3_lft1 (p : P3) : f3 θ x y z (dD1 zcons qk (lft p)) = e3 x y z (dD1 consI isk p) :=
  (hasDerivAt_y (actZ (θ := θ)) (lft p)).unique ((hasDerivAt_y actI p).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => f3_lft p))
theorem f3_lft2 (p : P3) : f3 θ x y z (dD2 zcons qk (lft p)) = e3 x y z (dD2 consI isk p) :=
  (hasDerivAt_z (actZ (θ := θ)) (lft p)).unique ((hasDerivAt_z actI p).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => f3_lft p))

/-! ### Contact points -/

theorem inOK_sound {A : Ap} (h : Root A θ) {X : Zr} {D : ℕ} {C : ℤ} {M : ℕ}
    (H : inOK A X D C M = true) : 0 < D ∧ 0 < M ∧ 0 < C ∧
      ∃ u : ℝ, (D : ℝ) * u = ez θ X ∧ 0 ≤ u ∧ u ≤ 1 ∧ |(M : ℝ) * u - C| ≤ 1 := by
  simp only [inOK, Bool.and_eq_true, Nat.blt_eq, pos_iff] at H
  obtain ⟨⟨hD, hM, hC⟩, h1, h2, h3⟩ := H
  have a1 := znn_sound h h1
  have a2 := znn_sound h h2
  have a3 := znn_sound h h3
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  simp only [ez_add, ez_sc, ez_int] at a1 a2 a3
  push_cast at a1 a2 a3
  have e : (D : ℝ) * (ez θ X / D) = ez θ X := by field_simp
  set u := ez θ X / D
  rw [← e] at a1 a2 a3
  have b2 : 0 ≤ M * u + (1 - C) := by
    refine nonneg_of_mul_nonneg_right (a := (D : ℝ)) ?_ hD'; linarith
  have b3 : 0 ≤ (C + 1) - M * u := by
    refine nonneg_of_mul_nonneg_right (a := (D : ℝ)) ?_ hD'; linarith
  refine ⟨hD, hM, hC, u, e, ?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine nonneg_of_mul_nonneg_right (a := (M : ℝ)) ?_ hM'; linarith
  · have : 0 ≤ 1 - u := by refine nonneg_of_mul_nonneg_right (a := (D : ℝ)) ?_ hD'; linarith
    linarith

end PFrameR3P7.Chk
