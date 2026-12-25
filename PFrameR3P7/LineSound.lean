module

public import PFrameR3P7.EvalSound

/-!
# Taylor expansion along a segment ending at a contact
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type} {θ x y z t : ℝ}

section line
variable {sb : α → List α → List α} {sk : ℕ → α → α} {e : α → ℝ}

/-- first derivative in the direction `(a, b, c)` -/
noncomputable def ld1 (sb : α → List α → List α) (sk : ℕ → α → α) (e : α → ℝ) (a b c x y z : ℝ)
    (p : List (List (List α))) : ℝ :=
  a * l3 e x y z (dD0 sb sk p) + b * l3 e x y z (dD1 sb sk p) + c * l3 e x y z (dD2 sb sk p)
/-- second derivative in the direction `(a, b, c)` -/
noncomputable def ld2 (sb : α → List α → List α) (sk : ℕ → α → α) (e : α → ℝ) (a b c x y z : ℝ)
    (p : List (List (List α))) : ℝ :=
  a ^ 2 * l3 e x y z (dD0 sb sk (dD0 sb sk p)) + b ^ 2 * l3 e x y z (dD1 sb sk (dD1 sb sk p))
    + c ^ 2 * l3 e x y z (dD2 sb sk (dD2 sb sk p))
    + 2 * (a * b) * l3 e x y z (dD1 sb sk (dD0 sb sk p))
    + 2 * (a * c) * l3 e x y z (dD2 sb sk (dD0 sb sk p))
    + 2 * (b * c) * l3 e x y z (dD2 sb sk (dD1 sb sk p))

theorem hasDerivAt_ld1 (h : Act sb sk e) (x y z a b c t : ℝ) (p : List (List (List α))) :
    HasDerivAt (fun s => ld1 sb sk e a b c (x + s * a) (y + s * b) (z + s * c) p)
      (ld2 sb sk e a b c (x + t * a) (y + t * b) (z + t * c) p) t := by
  have h0 := (hasDerivAt_l3 h x y z a b c t (dD0 sb sk p)).const_mul a
  have h1 := (hasDerivAt_l3 h x y z a b c t (dD1 sb sk p)).const_mul b
  have h2 := (hasDerivAt_l3 h x y z a b c t (dD2 sb sk p)).const_mul c
  refine ((h0.add h1).add h2).congr_deriv ?_
  rw [← dD_comm01 h, ← dD_comm02 h, ← dD_comm12 h]
  unfold ld2; ring
end line

theorem taylor1 {f f' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hp : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f' t) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt)
      (fun t _ => (h1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(h1 t).deriv]; exact hp t ht.1.le ht.2.le
  have := hm ⟨le_rfl, zero_le_one⟩ ⟨hs, hs1⟩ hs
  rwa [h0] at this
theorem taylor2 {f f' f'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t)
    (h2 : ∀ t, HasDerivAt f' (f'' t) t) (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hp : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f'' t) : 0 ≤ f 1 :=
  taylor1 h1 h0 (fun _ ht ht1 => taylor1 h2 h0' hp ht ht1) zero_le_one le_rfl

theorem seg {p q s : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |p + s * (q - p)| ≤ 1 := by
  rw [abs_le] at *
  constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2]

/-! ### Second derivatives of the Gram determinant -/

theorem Di_bounds (neg : Bool) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |e3 x y z (dD0 consI isk (dD0 consI isk (Di neg)))| ≤ 2 ∧
    |e3 x y z (dD1 consI isk (dD0 consI isk (Di neg)))| ≤ 2 ∧
    |e3 x y z (dD2 consI isk (dD0 consI isk (Di neg)))| ≤ 2 ∧
    |e3 x y z (dD1 consI isk (dD1 consI isk (Di neg)))| ≤ 2 ∧
    |e3 x y z (dD2 consI isk (dD1 consI isk (Di neg)))| ≤ 2 ∧
    |e3 x y z (dD2 consI isk (dD2 consI isk (Di neg)))| ≤ 2 := by
  have a00 : dD0 consI isk (dD0 consI isk (Di neg)) = [[[-2]]] := by cases neg <;> decide +kernel
  have a01 : dD1 consI isk (dD0 consI isk (Di neg)) = [[[0, bif neg then -2 else 2]], []] := by
    cases neg <;> decide +kernel
  have a02 : dD2 consI isk (dD0 consI isk (Di neg)) = [[[], [bif neg then -2 else 2]], [[]]] := by
    cases neg <;> decide +kernel
  have a11 : dD1 consI isk (dD1 consI isk (Di neg)) = [[[-2]], [], []] := by
    cases neg <;> decide +kernel
  have a12 : dD2 consI isk (dD1 consI isk (Di neg))
      = [[[], []], [[bif neg then -2 else 2]], []] := by
    cases neg <;> decide +kernel
  have a22 : dD2 consI isk (dD2 consI isk (Di neg)) = [[[-2], [], []], [[], []], [[]]] := by
    cases neg <;> decide +kernel
  rw [a00, a01, a02, a11, a12, a22]
  rw [abs_le] at hx hy hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases neg <;> simp only [e3, e2, e1, lev,
    Bool.cond_true, Bool.cond_false] <;> push_cast <;> rw [abs_le] <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-- closeness of the second derivatives -/
structure Near2 (θ H : ℝ) (S : Q3) (R : P3) (x y z : ℝ) : Prop where
  h00 : |H * f3 θ x y z (dD0 zcons qk (dD0 zcons qk S))
    - e3 x y z (dD0 consI isk (dD0 consI isk R))| ≤ 1419857
  h01 : |H * f3 θ x y z (dD1 zcons qk (dD0 zcons qk S))
    - e3 x y z (dD1 consI isk (dD0 consI isk R))| ≤ 1419857
  h02 : |H * f3 θ x y z (dD2 zcons qk (dD0 zcons qk S))
    - e3 x y z (dD2 consI isk (dD0 consI isk R))| ≤ 1419857
  h11 : |H * f3 θ x y z (dD1 zcons qk (dD1 zcons qk S))
    - e3 x y z (dD1 consI isk (dD1 consI isk R))| ≤ 1419857
  h12 : |H * f3 θ x y z (dD2 zcons qk (dD1 zcons qk S))
    - e3 x y z (dD2 consI isk (dD1 consI isk R))| ≤ 1419857
  h22 : |H * f3 θ x y z (dD2 zcons qk (dD2 zcons qk S))
    - e3 x y z (dD2 consI isk (dD2 consI isk R))| ≤ 1419857
/-- closeness of the first derivatives -/
structure Near1 (θ H : ℝ) (S : Q3) (R : P3) (x y z : ℝ) : Prop where
  h0 : |H * f3 θ x y z (dD0 zcons qk S) - e3 x y z (dD0 consI isk R)| ≤ 83521
  h1 : |H * f3 θ x y z (dD1 zcons qk S) - e3 x y z (dD1 consI isk R)| ≤ 83521
  h2 : |H * f3 θ x y z (dD2 zcons qk S) - e3 x y z (dD2 consI isk R)| ≤ 83521

theorem near_l3d' {A : Ap} (h : Root A θ) {d : ℤ} (hd : 0 < d) {S : Q3} {R : P3}
    (H : near3 A 17 d S R = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) {i j k : ℕ}
    (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) :
    |717897987691852588770249 / (d : ℝ) * l3d zcons qk (ez θ) i j k x y z S
      - l3d consI isk (fun a : ℤ => (a : ℝ)) i j k x y z R|
      ≤ 4913 * (17 ^ i * (17 ^ j * 17 ^ k)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := near_l3d (za := z0) (wb := 0) (c := 717897987691852588770249) (d := (d : ℝ)) (B := d)
    (actZ (θ := θ)) actI ez_z0 Int.cast_zero hd'.le (fun a b hab => near_sound h hab) hx hy hz
    hi hj hk S R H
  have e : 717897987691852588770249 / (d : ℝ) * l3d zcons qk (ez θ) i j k x y z S
      - l3d consI isk (fun a : ℤ => (a : ℝ)) i j k x y z R
      = (717897987691852588770249 * l3d zcons qk (ez θ) i j k x y z S
        - d * l3d consI isk (fun a : ℤ => (a : ℝ)) i j k x y z R) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  linarith

theorem near2_of {A : Ap} (h : Root A θ) {d : ℤ} (hd : 0 < d) {S : Q3} {R : P3}
    (H : near3 A 17 d S R = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    Near2 θ (717897987691852588770249 / d) S R x y z := by
  have key := fun {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) =>
    near_l3d' h hd H hx hy hz hi hj hk
  constructor <;> simp only [f3_eq_l3, e3_eq_l3]
  · rw [l3d_00, l3d_00]
    exact (key (i := 2) (j := 0) (k := 0) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_01, l3d_01]
    exact (key (i := 1) (j := 1) (k := 0) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_02, l3d_02]
    exact (key (i := 1) (j := 0) (k := 1) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_11, l3d_11]
    exact (key (i := 0) (j := 2) (k := 0) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_12, l3d_12]
    exact (key (i := 0) (j := 1) (k := 1) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_22, l3d_22]
    exact (key (i := 0) (j := 0) (k := 2) (by simp) (by simp) (by simp)).trans (by norm_num)
theorem near1_of {A : Ap} (h : Root A θ) {d : ℤ} (hd : 0 < d) {S : Q3} {R : P3}
    (H : near3 A 17 d S R = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    Near1 θ (717897987691852588770249 / d) S R x y z := by
  have key := fun {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) =>
    near_l3d' h hd H hx hy hz hi hj hk
  constructor <;> simp only [f3_eq_l3, e3_eq_l3]
  · rw [l3d_0, l3d_0]
    exact (key (i := 1) (j := 0) (k := 0) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_1, l3d_1]
    exact (key (i := 0) (j := 1) (k := 0) (by simp) (by simp) (by simp)).trans (by norm_num)
  · rw [l3d_2, l3d_2]
    exact (key (i := 0) (j := 0) (k := 1) (by simp) (by simp) (by simp)).trans (by norm_num)

/-! ### The two expansions -/

/-- a segment inside a box -/
structure Seg (C : ℤ) (M : ℕ) (u X : ℝ) : Prop where
  hM : 0 < M
  u0 : 0 ≤ u
  u1 : u ≤ 1
  x0 : 0 ≤ X
  x1 : X ≤ 1
  hu : |(M : ℝ) * u - C| ≤ 1
  hX : |(M : ℝ) * X - C| ≤ 1

theorem Seg.pt {C : ℤ} {M : ℕ} {u X s : ℝ} (h : Seg C M u X) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |u + s * (X - u)| ≤ 1 :=
  seg (abs_le.2 ⟨by linarith [h.u0], h.u1⟩) (abs_le.2 ⟨by linarith [h.x0], h.x1⟩) h0 h1
theorem Seg.box {C : ℤ} {M : ℕ} {u X s : ℝ} (h : Seg C M u X) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |((M : ℝ) * u - C) + s * (M * (X - u))| ≤ 1 := by
  have := seg h.hu h.hX h0 h1
  have e : ((M : ℝ) * u - C) + s * (M * (X - u))
    = ((M : ℝ) * u - C) + s * ((M * X - C) - (M * u - C)) := by ring
  rw [e]; exact this

theorem pert_bound {w a B : ℝ} {K M N : ℕ} {e : ℕ} (hM : 0 < M) (hN : 0 < N) (ha : |a| ≤ B)
    (hB : B ≤ e) : |(w + K * a / (M * N)) - w| ≤ ((K * e : ℕ) : ℝ) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ M * N := one_le_mul_of_one_le_of_one_le hM' hN'
  have h2 : (w + K * a / (M * N)) - w = K * a / (M * N) := by ring
  rw [h2, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < M * N)]
  push_cast
  refine (div_le_self (by positivity) h1).trans ?_
  exact mul_le_mul_of_nonneg_left (ha.trans hB) (Nat.cast_nonneg _)

theorem err_bound {a b g m : ℝ} (h : |a - b| ≤ 1419857) (hm : |m| ≤ 1) (hg : |g| ≤ 2) :
    |a - b - m * g| ≤ 1419859 := by
  have h1 : |m * g| ≤ 1 * 2 := by
    rw [abs_mul]; exact mul_le_mul hm hg (abs_nonneg _) zero_le_one
  have := abs_sub (a - b) (m * g)
  linarith

/-- expansion of order two at an interior or coplanar contact -/
theorem core2 {S : Q3} {R W : P3} {neg : Bool} {K : ℕ} {C0 C1 C2 : ℤ} {M0 M1 M2 : ℕ}
    {H n0 m0 l0 l1 l2 u0 u1 u2 X Y Z : ℝ} (hK : 0 < K) (hcv : cvxOK (K * 1419859) W = true)
    (hW : ∀ x y z u v w : ℝ, (M0 : ℝ) * u = C0 + x → (M1 : ℝ) * v = C1 + y → (M2 : ℝ) * w = C2 + z →
      e3 x y z W = K * (e3 u v w R - (n0 + l0 * u + l1 * v + l2 * w) * e3 u v w (Di neg)))
    (hS : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → Near2 θ H S R x y z) (hm : |m0 - n0| ≤ 1)
    (s0 : Seg C0 M0 u0 X) (s1 : Seg C1 M1 u1 Y) (s2 : Seg C2 M2 u2 Z)
    (h0 : f3 θ u0 u1 u2 S = 0)
    (hg : e3 u0 u1 u2 (Di neg) = 0 ∨ (m0 = 0 ∧ l0 = 0 ∧ l1 = 0 ∧ l2 = 0))
    (g0 : H * f3 θ u0 u1 u2 (dD0 zcons qk S)
      = (m0 + l0 * u0 + l1 * u1 + l2 * u2) * e3 u0 u1 u2 (dD0 consI isk (Di neg)))
    (g1 : H * f3 θ u0 u1 u2 (dD1 zcons qk S)
      = (m0 + l0 * u0 + l1 * u1 + l2 * u2) * e3 u0 u1 u2 (dD1 consI isk (Di neg)))
    (g2 : H * f3 θ u0 u1 u2 (dD2 zcons qk S)
      = (m0 + l0 * u0 + l1 * u1 + l2 * u2) * e3 u0 u1 u2 (dD2 consI isk (Di neg))) :
    (m0 + l0 * X + l1 * Y + l2 * Z) * e3 X Y Z (Di neg) ≤ H * f3 θ X Y Z S := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM0 : (0 : ℝ) < M0 := by exact_mod_cast s0.hM
  have hM1 : (0 : ℝ) < M1 := by exact_mod_cast s1.hM
  have hM2 : (0 : ℝ) < M2 := by exact_mod_cast s2.hM
  set a := X - u0 with ha
  set b := Y - u1 with hb
  set c := Z - u2 with hc
  let g : ℝ → ℝ := fun s => H * l3 (ez θ) (u0 + s * a) (u1 + s * b) (u2 + s * c) S
    - (m0 + l0 * (u0 + s * a) + l1 * (u1 + s * b) + l2 * (u2 + s * c))
      * l3 (fun a : ℤ => (a : ℝ)) (u0 + s * a) (u1 + s * b) (u2 + s * c) (Di neg)
  let g' : ℝ → ℝ := fun s => (K : ℝ)⁻¹ * ld1 consI isk (fun a : ℤ => (a : ℝ)) (M0 * a) (M1 * b)
      (M2 * c)
      ((M0 * u0 - C0) + s * (M0 * a)) ((M1 * u1 - C1) + s * (M1 * b))
      ((M2 * u2 - C2) + s * (M2 * c)) W
    + H * ld1 zcons qk (ez θ) a b c (u0 + s * a) (u1 + s * b) (u2 + s * c) S
    - ld1 consI isk (fun a : ℤ => (a : ℝ)) a b c (u0 + s * a) (u1 + s * b) (u2 + s * c) R
    - (m0 - n0) * ld1 consI isk (fun a : ℤ => (a : ℝ)) a b c (u0 + s * a) (u1 + s * b) (u2 + s * c)
      (Di neg)
  let g'' : ℝ → ℝ := fun s => (K : ℝ)⁻¹ * ld2 consI isk (fun a : ℤ => (a : ℝ)) (M0 * a) (M1 * b)
      (M2 * c) ((M0 * u0 - C0) + s * (M0 * a)) ((M1 * u1 - C1) + s * (M1 * b))
      ((M2 * u2 - C2) + s * (M2 * c)) W
    + H * ld2 zcons qk (ez θ) a b c (u0 + s * a) (u1 + s * b) (u2 + s * c) S
    - ld2 consI isk (fun a : ℤ => (a : ℝ)) a b c (u0 + s * a) (u1 + s * b) (u2 + s * c) R
    - (m0 - n0) * ld2 consI isk (fun a : ℤ => (a : ℝ)) a b c (u0 + s * a) (u1 + s * b) (u2 + s * c)
      (Di neg)
  have hg1 : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have k := ((((hasDerivAt_l3 actI (M0 * u0 - C0) (M1 * u1 - C1) (M2 * u2 - C2) (M0 * a) (M1 * b)
      (M2 * c) s W).const_mul (K : ℝ)⁻¹).add
      ((hasDerivAt_l3 (actZ (θ := θ)) u0 u1 u2 a b c s S).const_mul H)).sub
      (hasDerivAt_l3 actI u0 u1 u2 a b c s R)).sub
      ((hasDerivAt_l3 actI u0 u1 u2 a b c s (Di neg)).const_mul (m0 - n0))
    refine k.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have e := hW ((M0 * u0 - C0) + s * (M0 * a)) ((M1 * u1 - C1) + s * (M1 * b))
      ((M2 * u2 - C2) + s * (M2 * c)) (u0 + s * a) (u1 + s * b) (u2 + s * c) (by ring) (by ring)
      (by ring)
    simp only [e3_eq_l3] at e
    simp only [Pi.add_apply, Pi.sub_apply, g, e]
    field_simp
    ring
  have hg2 : ∀ s, HasDerivAt g' (g'' s) s := fun s =>
    ((((hasDerivAt_ld1 actI (M0 * u0 - C0) (M1 * u1 - C1) (M2 * u2 - C2) (M0 * a) (M1 * b)
      (M2 * c) s W).const_mul (K : ℝ)⁻¹).add
      ((hasDerivAt_ld1 (actZ (θ := θ)) u0 u1 u2 a b c s S).const_mul H)).sub
      (hasDerivAt_ld1 actI u0 u1 u2 a b c s R)).sub
      ((hasDerivAt_ld1 actI u0 u1 u2 a b c s (Di neg)).const_mul (m0 - n0))
  have hg0 : g 0 = 0 := by
    have e1 : l3 (ez θ) u0 u1 u2 S = 0 := h0
    simp only [g, zero_mul, add_zero, e1, mul_zero, zero_sub, neg_eq_zero]
    rcases hg with hg | ⟨rfl, rfl, rfl, rfl⟩
    · have e2 : l3 (fun a : ℤ => (a : ℝ)) u0 u1 u2 (Di neg) = 0 := hg
      rw [e2, mul_zero]
    · ring
  have hg0' : g' 0 = 0 := by
    have k1 := (hasDerivAt_l3 (actZ (θ := θ)) u0 u1 u2 a b c 0 S).const_mul H
    have k2 := hasDerivAt_l3 actI u0 u1 u2 a b c 0 (Di neg)
    have kl : ∀ v w : ℝ, HasDerivAt (fun s : ℝ => v + s * w) w 0 := fun v w => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add v
    have k3 : HasDerivAt (fun s => m0 + l0 * (u0 + s * a) + l1 * (u1 + s * b) + l2 * (u2 + s * c))
        (l0 * a + l1 * b + l2 * c) 0 :=
      ((((kl u0 a).const_mul l0).const_add m0).add ((kl u1 b).const_mul l1)).add
        ((kl u2 c).const_mul l2)
    have k4 := (hg1 0).unique (k1.sub (k3.mul k2))
    rw [k4]
    simp only [zero_mul, add_zero, ← f3_eq_l3, ← e3_eq_l3]
    have k5 : (l0 * a + l1 * b + l2 * c) * e3 u0 u1 u2 (Di neg) = 0 := by
      rcases hg with hg | ⟨rfl, rfl, rfl, rfl⟩
      · rw [hg, mul_zero]
      · ring
    linear_combination a * g0 + b * g1 + c * g2 - k5
  have hpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g'' s := fun s h0 h1 => by
    have n := hS _ _ _ (s0.pt h0 h1) (s1.pt h0 h1) (s2.pt h0 h1)
    obtain ⟨d00, d01, d02, d11, d12, d22⟩ := Di_bounds neg (s0.pt h0 h1) (s1.pt h0 h1) (s2.pt h0 h1)
    have ce : (1419859 : ℝ) ≤ ((1419859 : ℕ) : ℝ) := by norm_num
    have key := cvx_sound hcv (s0.box h0 h1) (s1.box h0 h1) (s2.box h0 h1)
      (pert_bound s0.hM s0.hM (err_bound n.h00 hm d00) ce)
      (pert_bound s0.hM s1.hM (err_bound n.h01 hm d01) ce)
      (pert_bound s0.hM s2.hM (err_bound n.h02 hm d02) ce)
      (pert_bound s1.hM s1.hM (err_bound n.h11 hm d11) ce)
      (pert_bound s1.hM s2.hM (err_bound n.h12 hm d12) ce)
      (pert_bound s2.hM s2.hM (err_bound n.h22 hm d22) ce) (M0 * a) (M1 * b) (M2 * c)
    refine nonneg_of_mul_nonneg_right (a := (K : ℝ)) (key.trans_eq ?_) hK'
    simp only [g'', ld2, f3_eq_l3, e3_eq_l3, ← ha, ← hb, ← hc]
    field_simp
    ring
  have := taylor2 hg1 hg2 hg0 hg0' hpos
  have e0 : u0 + 1 * a = X := by rw [ha]; ring
  have e1 : u1 + 1 * b = Y := by rw [hb]; ring
  have e2 : u2 + 1 * c = Z := by rw [hc]; ring
  simp only [g, e0, e1, e2] at this
  exact sub_nonneg.1 this

/-- expansion of order one at the corner `(1, 1, 1)` -/
theorem core1 {S : Q3} {R W : P3} {K : ℕ} {C0 C1 C2 : ℤ} {M0 M1 M2 : ℕ}
    {H X Y Z : ℝ} (hK : 0 < K) (hcv : decOK (K * 83521) W = true)
    (hW : ∀ x y z u v w : ℝ, (M0 : ℝ) * u = C0 + x → (M1 : ℝ) * v = C1 + y → (M2 : ℝ) * w = C2 + z →
      e3 x y z W = K * e3 u v w R)
    (hS : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → Near1 θ H S R x y z)
    (s0 : Seg C0 M0 1 X) (s1 : Seg C1 M1 1 Y) (s2 : Seg C2 M2 1 Z)
    (h0 : f3 θ 1 1 1 S = 0) : 0 ≤ H * f3 θ X Y Z S := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM0 : (0 : ℝ) < M0 := by exact_mod_cast s0.hM
  have hM1 : (0 : ℝ) < M1 := by exact_mod_cast s1.hM
  have hM2 : (0 : ℝ) < M2 := by exact_mod_cast s2.hM
  set a := X - 1 with ha
  set b := Y - 1 with hb
  set c := Z - 1 with hc
  let g : ℝ → ℝ := fun s => H * l3 (ez θ) (1 + s * a) (1 + s * b) (1 + s * c) S
  let g' : ℝ → ℝ := fun s => (K : ℝ)⁻¹ * ld1 consI isk (fun a : ℤ => (a : ℝ)) (M0 * a) (M1 * b)
      (M2 * c)
      ((M0 * 1 - C0) + s * (M0 * a)) ((M1 * 1 - C1) + s * (M1 * b))
      ((M2 * 1 - C2) + s * (M2 * c)) W
    + H * ld1 zcons qk (ez θ) a b c (1 + s * a) (1 + s * b) (1 + s * c) S
    - ld1 consI isk (fun a : ℤ => (a : ℝ)) a b c (1 + s * a) (1 + s * b) (1 + s * c) R
  have hg1 : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have k := (((hasDerivAt_l3 actI (M0 * 1 - C0) (M1 * 1 - C1) (M2 * 1 - C2) (M0 * a) (M1 * b)
      (M2 * c) s W).const_mul (K : ℝ)⁻¹).add
      ((hasDerivAt_l3 (actZ (θ := θ)) 1 1 1 a b c s S).const_mul H)).sub
      (hasDerivAt_l3 actI 1 1 1 a b c s R)
    refine k.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have e := hW ((M0 * 1 - C0) + s * (M0 * a)) ((M1 * 1 - C1) + s * (M1 * b))
      ((M2 * 1 - C2) + s * (M2 * c)) (1 + s * a) (1 + s * b) (1 + s * c) (by ring) (by ring)
      (by ring)
    simp only [e3_eq_l3] at e
    simp only [Pi.add_apply, Pi.sub_apply, g, e]
    field_simp
    ring
  have hg0 : g 0 = 0 := by
    have e1 : l3 (ez θ) 1 1 1 S = 0 := h0
    simp only [g, zero_mul, add_zero, e1, mul_zero]
  have hpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g' s := fun s h0 h1 => by
    have n := hS _ _ _ (s0.pt h0 h1) (s1.pt h0 h1) (s2.pt h0 h1)
    have ce : (83521 : ℝ) ≤ ((83521 : ℕ) : ℝ) := by norm_num
    have one : 0 < 1 := one_pos
    obtain ⟨k0, k1, k2⟩ := dec_sound hcv (s0.box h0 h1) (s1.box h0 h1) (s2.box h0 h1)
      (pert_bound s0.hM one n.h0 ce) (pert_bound s1.hM one n.h1 ce) (pert_bound s2.hM one n.h2 ce)
    have a0 : a ≤ 0 := by linarith [s0.x1]
    have b0 : b ≤ 0 := by linarith [s1.x1]
    have c0 : c ≤ 0 := by linarith [s2.x1]
    have p0 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hM0.le a0) k0
    have p1 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hM1.le b0) k1
    have p2 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hM2.le c0) k2
    refine nonneg_of_mul_nonneg_right (a := (K : ℝ))
      ((add_nonneg (add_nonneg p0 p1) p2).trans_eq ?_) hK'
    simp only [g', ld1, f3_eq_l3, e3_eq_l3, ← ha, ← hb, ← hc, Nat.cast_one]
    field_simp
    ring
  have := taylor1 hg1 hg0 hpos zero_le_one le_rfl
  have e0 : 1 + 1 * a = X := by rw [ha]; ring
  have e1 : 1 + 1 * b = Y := by rw [hb]; ring
  have e2 : 1 + 1 * c = Z := by rw [hc]; ring
  simp only [g, e0, e1, e2] at this
  exact this

end PFrameR3P7.Chk
