module

public import PFrameR3P7.ThreePoint
public import PFrameR3P7.EvalSound

/-!
# From nonnegativity of the slack polynomial to the energy bound
-/

@[expose] public section

open MeasureTheory

namespace PFrameR3P7

open Chk

variable {n : ℕ} {θ : ℝ}

theorem continuous_lev {α : Type} (e : α → ℝ) (l : List α) : Continuous fun t => lev e t l := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => simp only [lev]; fun_prop

theorem continuous_f1 (v : Q1) : Continuous fun t => f1 θ t v := continuous_lev _ _

theorem continuous_qv (u : List ℤ) (P : List Q1) : Continuous fun t => qv θ t u P := by
  induction u generalizing P with
  | nil => simp only [qv]; exact continuous_const
  | cons a u ih =>
    cases P with
    | nil => simp only [qv]; exact continuous_const
    | cons p P =>
      have h1 := ih P
      have h2 := continuous_f1 (θ := θ) p
      simp only [qv]; fun_prop

theorem continuous_kerV (bl : List Blk) :
    Continuous fun p : ℝ × ℝ × ℝ => kerV θ p.1 p.2.1 p.2.2 bl := by
  have h1 : ∀ l : List Tm, Continuous fun p : ℝ × ℝ × ℝ => tmV p.1 p.2.1 p.2.2 l := fun l => by
    induction l with
    | nil => exact continuous_const
    | cons a l ih => simp only [tmV, List.map_cons, List.sum_cons] at ih ⊢; fun_prop
  have h2 : ∀ (P : List Q1) (l : List Sq),
      Continuous fun p : ℝ × ℝ × ℝ => sqV θ p.1 p.2.1 P l := fun P l => by
    induction l with
    | nil => exact continuous_const
    | cons a l ih =>
      have := continuous_qv (θ := θ) a.u P
      simp only [sqV, List.map_cons, List.sum_cons] at ih ⊢; fun_prop
  induction bl with
  | nil => exact continuous_const
  | cons a l ih =>
    have a1 := h1 a.tm
    have a2 := h2 a.P a.sq
    simp only [kerV, List.map_cons, List.sum_cons] at ih ⊢; fun_prop

/-! ### The kernel is a sum of squares -/

/-- the kernel has the zonal form of a positive semidefinite kernel -/
def KerSOS (n : ℕ) (θ : ℝ) (bl : List Blk) : Prop :=
  ∃ K : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) → ℝ, SOS K ∧
    ∀ a b p q, ip n p p = 1 - a ^ 2 → ip n q q = 1 - b ^ 2 →
      K (a, p) (b, q) = kerV θ a b (ip n p q + a * b) bl

theorem KerSOS.nil : KerSOS n θ [] := ⟨_, SOS.zero, fun _ _ _ _ _ _ => rfl⟩

theorem KerSOS.cons {k : Blk} {bl : List Blk} (h : KerSOS n θ bl) (Z : ℝ → ℝ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hZ : SOS fun x y : Fin n → ℝ => Z (ip n x y) (ip n x x * ip n y y))
    (htm : ∀ a b t, tmV a b t k.tm = c * Z (t - a * b) ((1 - a ^ 2) * (1 - b ^ 2)))
    (hsq : ∀ q ∈ k.sq, 0 ≤ ez θ q.w) : KerSOS n θ (k :: bl) := by
  obtain ⟨K, hK, hKv⟩ := h
  have key : ∀ l : List Sq, (∀ q ∈ l, 0 ≤ ez θ q.w) →
      SOS fun x y : ℝ × (Fin n → ℝ) => x.1 ^ k.e * y.1 ^ k.e *
        (c * Z (ip n x.2 y.2) (ip n x.2 x.2 * ip n y.2 y.2) * sqV θ x.1 y.1 k.P l) := by
    intro l
    induction l with
    | nil => exact fun _ => SOS.zero.congr fun x y => by simp [sqV]
    | cons s l ih =>
      intro hl
      have h1 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hg : Continuous fun x : ℝ × (Fin n → ℝ) => x.1 ^ k.e * qv θ x.1 s.u k.P := by
        have := continuous_qv (θ := θ) s.u k.P
        fun_prop
      have h2 := (hZ.comp (continuous_snd (X := ℝ))).smul
        (mul_nonneg hc (hl s List.mem_cons_self)) hg
      refine (h2.add h1).congr fun x y => ?_
      simp only [sqV, List.map_cons, List.sum_cons]
      ring
  refine ⟨_, (key k.sq hsq).add hK, fun a b p q hp hq => ?_⟩
  simp only [hKv a b p q hp hq, kerV, List.map_cons, List.sum_cons, htm, hp, hq,
    add_sub_cancel_right]

theorem sqV_symm (a b : ℝ) (P : List Q1) (l : List Sq) : sqV θ a b P l = sqV θ b a P l := by
  simp only [sqV, mul_comm (qv θ a _ _)]

theorem kerV_symm {bl : List Blk} (h : ∀ k ∈ bl, ∀ a b t, tmV a b t k.tm = tmV b a t k.tm)
    (a b t : ℝ) : kerV θ a b t bl = kerV θ b a t bl := by
  unfold kerV
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [h k hk a b t, sqV_symm a b, mul_comm (a ^ k.e)]

/-! ### The slack on all of the cube -/

variable {d : ℤ} {l : Zr} {bl : List Blk}

theorem slackV_all (hsym : ∀ a b t, kerV θ a b t bl = kerV θ b a t bl)
    (hs : ∀ neg x y z, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → 0 ≤ gd (sgn neg) x y z →
      0 ≤ slackV θ d l neg bl x y z) (neg : Bool) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hz1 : z ≤ 1) (hD : 0 ≤ gd (sgn neg) x y z) :
    0 ≤ slackV θ d l neg bl x y z := by
  have s1 : ∀ a b c, slackV θ d l neg bl a b c = slackV θ d l neg bl b a c := fun a b c => by
    simp only [slackV]
    rw [hsym b c, hsym a b, hsym c a]; ring
  have s2 : ∀ a b c, slackV θ d l neg bl a b c = slackV θ d l neg bl a c b := fun a b c => by
    simp only [slackV]
    rw [hsym b c, hsym a b, hsym c a]; ring
  have d1 : ∀ a b c, gd (sgn neg) a b c = gd (sgn neg) b a c := fun a b c => by simp only [gd]; ring
  have d2 : ∀ a b c, gd (sgn neg) a b c = gd (sgn neg) a c b := fun a b c => by simp only [gd]; ring
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  · exact hs neg x y z hx h1 h2 hz1 hD
  · exact hs neg x y z hx h1 h2 hz1 hD
  · rw [s2]; rw [d2] at hD; exact hs neg x z y hx h3 h2 hy1 hD
  · rw [s2, s1]; rw [d2, d1] at hD; exact hs neg z x y hz h3 h1 hy1 hD
  · rw [s1]; rw [d1] at hD; exact hs neg y x z hy h1 h3 hz1 hD
  · rw [s1, s2]; rw [d1, d2] at hD; exact hs neg y z x hy h2 h3 hx1 hD
  · rw [s1, s2, s1]; rw [d1, d2, d1] at hD; exact hs neg z y x hz h2 h1 hx1 hD
  · rw [s1, s2, s1]; rw [d1, d2, d1] at hD; exact hs neg z y x hz h2 h1 hx1 hD

theorem gram_nonneg {m : ℕ} (x y z : Eu m) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * (inner ℝ x y * inner ℝ y z * inner ℝ z x) - inner ℝ x y ^ 2 - inner ℝ y z ^ 2
      - inner ℝ z x ^ 2 := by
  have h := real_inner_mul_inner_self_le (x - inner ℝ z x • z) (y - inner ℝ y z • z)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hx, hy, hz,
    real_inner_comm z x, real_inner_comm z y] at h
  simp only [real_inner_comm y z] at h ⊢
  nlinarith

theorem energy_bound (hK : KerSOS n θ bl) (hd : 0 < d)
    (hsym : ∀ a b t, kerV θ a b t bl = kerV θ b a t bl)
    (hs : ∀ neg x y z, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → 0 ≤ gd (sgn neg) x y z →
      0 ≤ slackV θ d l neg bl x y z) {L : ℝ} (hL : ez θ l = -(3 * d * L))
    (μ : ProbabilityMeasure (Sp (n + 1))) : L ≤ ∫ x : Sp (n + 1), ∫ y : Sp (n + 1),
      |inner ℝ (x : Eu (n + 1)) (y : Eu (n + 1))| ^ (7 : ℝ)
        ∂(μ : Measure (Sp (n + 1))) ∂(μ : Measure (Sp (n + 1))) := by
  obtain ⟨K, hK, hKv⟩ := hK
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let c : Sp (n + 1) → Sp (n + 1) → ℝ := fun x y => inner ℝ (x : Eu (n + 1)) y
  have nz : ∀ x : Sp (n + 1), ‖(x : Eu (n + 1))‖ = 1 := fun x => by simp
  have cc : Continuous fun p : Sp (n + 1) × Sp (n + 1) => c p.1 p.2 := by
    simp only [c]; fun_prop
  have cs : ∀ x y, c x y = c y x := fun x y => real_inner_comm _ _
  have c1 : ∀ x y, |c x y| ≤ 1 := fun x y => by
    have := abs_real_inner_le_norm (x : Eu (n + 1)) y
    rwa [nz, nz, one_mul] at this
  let G : ℝ → ℝ → ℝ → ℝ := fun a b t => kerV θ a b t bl / (3 * d)
  have hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2 :=
    (continuous_kerV bl).div_const _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).exists_bound_of_continuousOn
    hG.continuousOn
  let T : Sp (n + 1) → Sp (n + 1) → Sp (n + 1) → ℝ := fun z x y =>
    G |c x z| |c y z| (sg (c x z) * sg (c y z) * c x y)
  have hpos := fun z => kernel_integral_nonneg (μ : Measure (Sp (n + 1)))
    (fun a b t => kerV θ a b t bl) hK hKv z
  have hT : Measurable fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) => T p.1 p.2.1 p.2.2 := by
    have m1 : Measurable fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) => c p.2.1 p.1 :=
      (cc.comp (by fun_prop : Continuous fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) =>
        (p.2.1, p.1))).measurable
    have m2 : Measurable fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) => c p.2.2 p.1 :=
      (cc.comp (by fun_prop : Continuous fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) =>
        (p.2.2, p.1))).measurable
    have m3 : Measurable fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) => c p.2.1 p.2.2 :=
      (cc.comp (by fun_prop : Continuous fun p : Sp (n + 1) × Sp (n + 1) × Sp (n + 1) =>
        (p.2.1, p.2.2))).measurable
    exact hG.measurable.comp ((continuous_abs.measurable.comp m1).prodMk
      ((continuous_abs.measurable.comp m2).prodMk
        (((measurable_sg.comp m1).mul (measurable_sg.comp m2)).mul m3)))
  have hTb : ∀ z x y, |T z x y| ≤ max C 1 := fun z x y => by
    refine (hC (|c x z|, |c y z|, sg (c x z) * sg (c y z) * c x y) ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · simpa using c1 x z
    · simpa using c1 y z
    · simpa [abs_mul, sg_abs] using c1 x y
  have e7 : ∀ x y : Sp (n + 1), |c x y| ^ (7 : ℝ) = |c x y| ^ 7 := fun x y => by
    exact_mod_cast Real.rpow_natCast |c x y| 7
  have main := bound_of_pointwise (μ : Measure (Sp (n + 1))) T (fun x y => |c x y| ^ 7) L (max C 1)
    hT hTb ((cc.abs.pow 7).measurable) (fun x y => by
      rw [abs_pow, abs_abs]
      exact (pow_le_one₀ (abs_nonneg _) (c1 x y)).trans (le_max_right _ _))
    (fun z => by
      have h := hpos z
      have e : ∫ x, ∫ y, T z x y ∂(μ : Measure (Sp (n + 1))) ∂(μ : Measure (Sp (n + 1)))
          = (∫ x, ∫ y, kerV θ |c x z| |c y z| (sg (c x z) * sg (c y z) * c x y) bl
            ∂(μ : Measure (Sp (n + 1))) ∂(μ : Measure (Sp (n + 1)))) / (3 * d) := by
        simp only [T, G, integral_div]
      rw [e]
      exact div_nonneg h (by positivity))
    (fun z x y => ?_)
  · simp only [c] at main e7
    simp only [e7]
    exact main
  · obtain ⟨neg, hneg⟩ : ∃ neg : Bool, sgn neg = sg (c x y) * sg (c y z) * sg (c z x) := by
      rcases sg_cases (c x y) with h1 | h1 <;> rcases sg_cases (c y z) with h2 | h2 <;>
        rcases sg_cases (c z x) with h3 | h3 <;> rw [h1, h2, h3]
      · exact ⟨false, by simp [sgn]⟩
      · exact ⟨true, by simp [sgn]⟩
      · exact ⟨true, by simp [sgn]⟩
      · exact ⟨false, by simp [sgn]⟩
      · exact ⟨true, by simp [sgn]⟩
      · exact ⟨false, by simp [sgn]⟩
      · exact ⟨false, by simp [sgn]⟩
      · exact ⟨true, by simp [sgn]⟩
    have ab : ∀ t, t = sg t * |t| := fun t => by
      rw [← sg_mul t, ← mul_assoc, sg_mul_self, one_mul]
    have q := fun t => sg_mul_self t
    have hD : 0 ≤ gd (sgn neg) |c x y| |c y z| |c z x| := by
      have h := gram_nonneg (x : Eu (n + 1)) y z (nz x) (nz y) (nz z)
      have e : sgn neg * (|c x y| * |c y z| * |c z x|) = c x y * c y z * c z x := by
        rw [hneg]
        calc _ = (sg (c x y) * |c x y|) * (sg (c y z) * |c y z|) * (sg (c z x) * |c z x|) := by ring
          _ = _ := by rw [← ab, ← ab, ← ab]
      have e' : gd (sgn neg) |c x y| |c y z| |c z x|
          = 1 + 2 * (c x y * c y z * c z x) - c x y ^ 2 - c y z ^ 2 - c z x ^ 2 := by
        simp only [gd, sq_abs]; rw [← e]; ring
      rw [e']; exact h
    have hS := slackV_all hsym hs neg _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (c1 x y)
      (c1 y z) (c1 z x) hD
    have t1 : sg (c x z) * sg (c y z) * c x y = sgn neg * |c x y| := by
      rw [hneg, cs x z]
      linear_combination (sg (c z x) * sg (c y z)) * ab (c x y)
    have t2 : sg (c y x) * sg (c z x) * c y z = sgn neg * |c y z| := by
      rw [hneg, cs y x]
      linear_combination (sg (c x y) * sg (c z x)) * ab (c y z)
    have t3 : sg (c z y) * sg (c x y) * c z x = sgn neg * |c z x| := by
      rw [hneg, cs z y]
      linear_combination (sg (c y z) * sg (c x y)) * ab (c z x)
    simp only [T, G]
    rw [t1, t2, t3, cs x z, cs y x, cs z y, hsym |c z x| |c y z|, hsym |c x y| |c z x|,
      hsym |c y z| |c x y|]
    simp only [slackV, hL] at hS
    rw [← sub_nonneg]
    have : (|c x y| ^ 7 + |c y z| ^ 7 + |c z x| ^ 7) / 3
        - (L + (kerV θ |c y z| |c z x| (sgn neg * |c x y|) bl / (3 * d)
          + kerV θ |c z x| |c x y| (sgn neg * |c y z|) bl / (3 * d)
          + kerV θ |c x y| |c y z| (sgn neg * |c z x|) bl / (3 * d)))
        = (d * (|c x y| ^ 7 + |c y z| ^ 7 + |c z x| ^ 7) + -(3 * d * L)
          - (kerV θ |c y z| |c z x| (sgn neg * |c x y|) bl
            + kerV θ |c x y| |c y z| (sgn neg * |c z x|) bl
            + kerV θ |c z x| |c x y| (sgn neg * |c y z|) bl)) / (3 * d) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg hS (by positivity)

end PFrameR3P7
