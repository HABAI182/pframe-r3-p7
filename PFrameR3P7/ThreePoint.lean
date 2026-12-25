module

public import PFrameR3P7.Sphere
public import PFrameR3P7.Harmonic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The three-point bound: from a pointwise inequality to the energy
-/

@[expose] public section

open MeasureTheory

namespace PFrameR3P7

section abstract_bound
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- cyclic rotation of the coordinates preserves the triple product measure -/
theorem measurePreserving_rot : MeasurePreserving
    (fun p : X × X × X => (p.2.1, p.2.2, p.1)) (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (measurePreserving_prodAssoc μ μ μ).comp
    (Measure.measurePreserving_swap (μ := μ) (ν := μ.prod μ))

theorem integral_rot {H : X × X × X → ℝ} (hH : Measurable H) :
    ∫ p, H (p.2.1, p.2.2, p.1) ∂(μ.prod (μ.prod μ)) = ∫ p, H p ∂(μ.prod (μ.prod μ)) := by
  have h := measurePreserving_rot μ
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hH.aestronglyMeasurable).symm

omit μ in
theorem integral_three {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (L : ℝ) {A A1 A2 F F1 F2 : Ω → ℝ} (hA : Integrable A ρ) (hA1 : Integrable A1 ρ)
    (hA2 : Integrable A2 ρ) (hF : Integrable F ρ) (hF1 : Integrable F1 ρ) (hF2 : Integrable F2 ρ)
    (h : ∀ p, L + (A p + A1 p + A2 p) ≤ (F p + F1 p + F2 p) / 3) :
    L + (∫ p, A p ∂ρ + ∫ p, A1 p ∂ρ + ∫ p, A2 p ∂ρ)
      ≤ (∫ p, F p ∂ρ + ∫ p, F1 p ∂ρ + ∫ p, F2 p ∂ρ) / 3 := by
  have hs : Integrable (fun p => A p + A1 p + A2 p) ρ := (hA.add hA1).add hA2
  have ht : Integrable (fun p => F p + F1 p + F2 p) ρ := (hF.add hF1).add hF2
  have h1 : ∫ p, (L + (A p + A1 p + A2 p)) ∂ρ
      = L + (∫ p, A p ∂ρ + ∫ p, A1 p ∂ρ + ∫ p, A2 p ∂ρ) := by
    have e : ∫ p, (A p + A1 p) ∂ρ = ∫ p, A p ∂ρ + ∫ p, A1 p ∂ρ := integral_add hA hA1
    have e' : ∫ p, (A p + A1 p + A2 p) ∂ρ = ∫ p, (A p + A1 p) ∂ρ + ∫ p, A2 p ∂ρ :=
      integral_add (hA.add hA1) hA2
    rw [integral_add (integrable_const L) hs, e', e]
    simp
  have h2 : ∫ p, (F p + F1 p + F2 p) / 3 ∂ρ
      = (∫ p, F p ∂ρ + ∫ p, F1 p ∂ρ + ∫ p, F2 p ∂ρ) / 3 := by
    have e : ∫ p, (F p + F1 p) ∂ρ = ∫ p, F p ∂ρ + ∫ p, F1 p ∂ρ := integral_add hF hF1
    have e' : ∫ p, (F p + F1 p + F2 p) ∂ρ = ∫ p, (F p + F1 p) ∂ρ + ∫ p, F2 p ∂ρ :=
      integral_add (hF.add hF1) hF2
    rw [integral_div, e', e]
  rw [← h1, ← h2]
  exact integral_mono ((integrable_const L).add hs) (ht.div_const 3) h

theorem bound_of_pointwise (T : X → X → X → ℝ) (f : X → X → ℝ) (L C : ℝ)
    (hT : Measurable fun p : X × X × X => T p.1 p.2.1 p.2.2) (hTb : ∀ z x y, |T z x y| ≤ C)
    (hf : Measurable fun p : X × X => f p.1 p.2) (hfb : ∀ x y, |f x y| ≤ C)
    (hpos : ∀ z, 0 ≤ ∫ x, ∫ y, T z x y ∂μ ∂μ)
    (h : ∀ z x y, L + (T z x y + T x y z + T y z x) ≤ (f x y + f y z + f z x) / 3) :
    L ≤ ∫ x, ∫ y, f x y ∂μ ∂μ := by
  set ρ := μ.prod (μ.prod μ)
  have hrot : Measurable fun p : X × X × X => (p.2.1, p.2.2, p.1) := by fun_prop
  have hF : Measurable fun p : X × X × X => f p.2.1 p.2.2 := hf.comp measurable_snd
  have bd : ∀ {H : X × X × X → ℝ}, Measurable H → (∀ p, |H p| ≤ C) → Integrable H ρ :=
    fun hm hb => Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  have iT := bd hT fun p => hTb _ _ _
  have iT1 := bd (hT.comp hrot) fun p => hTb _ _ _
  have iT2 := bd ((hT.comp hrot).comp hrot) fun p => hTb _ _ _
  have iF := bd hF fun p => hfb _ _
  have iF1 := bd (hF.comp hrot) fun p => hfb _ _
  have iF2 := bd ((hF.comp hrot).comp hrot) fun p => hfb _ _
  have eT1 : ∫ p, ((fun p : X × X × X => T p.1 p.2.1 p.2.2) ∘ fun p => (p.2.1, p.2.2, p.1)) p ∂ρ
      = ∫ p, T p.1 p.2.1 p.2.2 ∂ρ := integral_rot μ hT
  have eT2 : ∫ p, (((fun p : X × X × X => T p.1 p.2.1 p.2.2) ∘ fun p => (p.2.1, p.2.2, p.1))
      ∘ fun p => (p.2.1, p.2.2, p.1)) p ∂ρ = ∫ p, T p.1 p.2.1 p.2.2 ∂ρ :=
    (integral_rot μ (hT.comp hrot)).trans eT1
  have eF1 : ∫ p, ((fun p : X × X × X => f p.2.1 p.2.2) ∘ fun p => (p.2.1, p.2.2, p.1)) p ∂ρ
      = ∫ p, f p.2.1 p.2.2 ∂ρ := integral_rot μ hF
  have eF2 : ∫ p, (((fun p : X × X × X => f p.2.1 p.2.2) ∘ fun p => (p.2.1, p.2.2, p.1))
      ∘ fun p => (p.2.1, p.2.2, p.1)) p ∂ρ = ∫ p, f p.2.1 p.2.2 ∂ρ :=
    (integral_rot μ (hF.comp hrot)).trans eF1
  have eT : 0 ≤ ∫ p, T p.1 p.2.1 p.2.2 ∂ρ := by
    rw [integral_prod _ iT]
    refine integral_nonneg fun z => ?_
    have hz : Measurable fun q : X × X => T z q.1 q.2 := hT.comp measurable_prodMk_left
    have : Integrable (fun q : X × X => T z q.1 q.2) (μ.prod μ) :=
      Integrable.of_bound hz.aestronglyMeasurable C (Filter.Eventually.of_forall fun q => hTb _ _ _)
    change 0 ≤ ∫ q, T z q.1 q.2 ∂(μ.prod μ)
    rw [integral_prod _ this]
    exact hpos z
  have eF : ∫ p, f p.2.1 p.2.2 ∂ρ = ∫ x, ∫ y, f x y ∂μ ∂μ := by
    have i2 : Integrable (fun q : X × X => f q.1 q.2) (μ.prod μ) :=
      Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun q => hfb _ _)
    rw [integral_prod _ iF]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_prod _ i2
  have key := integral_three ρ L iT iT1 iT2 iF iF1 iF2 (fun p => h p.1 p.2.1 p.2.2)
  rw [eT1, eT2, eF1, eF2, eF] at key
  linarith

theorem integral_sos_nonneg {N : ℕ} (g : Fin N → X → ℝ) (C : ℝ) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i x, |g i x| ≤ C) : 0 ≤ ∫ x, ∫ y, ∑ i, g i x * g i y ∂μ ∂μ := by
  have hi : ∀ i, Integrable (g i) μ := fun i =>
    Integrable.of_bound (hg i).aestronglyMeasurable C (Filter.Eventually.of_forall (hb i))
  have h1 : ∀ x, ∫ y, ∑ i, g i x * g i y ∂μ = ∑ i, g i x * ∫ y, g i y ∂μ := fun x => by
    rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (hi i).mul_const _]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_mul_const]
  exact mul_self_nonneg _
end abstract_bound

/-- a sign with values `±1` -/
noncomputable def sg (t : ℝ) : ℝ := if t < 0 then -1 else 1

theorem sg_mul_self (t : ℝ) : sg t * sg t = 1 := by unfold sg; split <;> norm_num
theorem sg_mul (t : ℝ) : sg t * t = |t| := by
  unfold sg
  split
  · next h => rw [abs_of_neg h]; ring
  · next h => rw [abs_of_nonneg (not_lt.1 h)]; ring
theorem measurable_sg : Measurable sg :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const
theorem sg_abs (t : ℝ) : |sg t| = 1 := by unfold sg; split <;> norm_num
theorem sg_cases (t : ℝ) : sg t = 1 ∨ sg t = -1 := by unfold sg; split <;> simp

/-- the ambient space -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {n : ℕ}

theorem exists_coords (z : Eu (n + 1)) (hz : ‖z‖ = 1) : ∃ A : Eu (n + 1) → Fin n → ℝ,
    Continuous A ∧ ∀ v w, ip n (A v) (A w) = inner ℝ v w - inner ℝ v z * inner ℝ w z := by
  have ho : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict fun _ => z) :=
    ⟨fun _ => hz, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = z := hb 0 rfl
  refine ⟨fun v i => inner ℝ v (b i.succ), by fun_prop, fun v w => ?_⟩
  have h := b.sum_inner_mul_inner v w
  rw [Fin.sum_univ_succ, h0] at h
  unfold ip
  have h2 : ∀ i : Fin n, inner ℝ (b i.succ) w = inner ℝ w (b i.succ) := fun i => real_inner_comm _ _
  simp only [h2, real_inner_comm w z] at h
  linarith

theorem kernel_integral_abstract {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (Φ : ℝ → ℝ → ℝ → ℝ)
    {K : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) → ℝ} (hK : SOS K)
    (hΦ : ∀ a b p q, ip n p p = 1 - a ^ 2 → ip n q q = 1 - b ^ 2 →
      K (a, p) (b, q) = Φ a b (ip n p q + a * b)) {c : X → ℝ} {A : X → Fin n → ℝ}
    (hc : Measurable c) (hA : Measurable A) (hn : ∀ x, ip n (A x) (A x) = 1 - c x ^ 2) :
    0 ≤ ∫ x, ∫ y, Φ |c x| |c y| (sg (c x) * sg (c y) * (ip n (A x) (A y) + c x * c y)) ∂μ ∂μ := by
  obtain ⟨N, f, hf, h⟩ := hK
  let u : X → ℝ × (Fin n → ℝ) := fun x => (|c x|, sg (c x) • A x)
  have hu : Measurable u :=
    (continuous_abs.measurable.comp hc).prodMk ((measurable_sg.comp hc).smul hA)
  have ips : ∀ (s t : ℝ) (p q : Fin n → ℝ), ip n (s • p) (t • q) = s * t * ip n p q := by
    intro s t p q
    simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ x, ip n (u x).2 (u x).2 = 1 - (u x).1 ^ 2 := fun x => by
    simp only [u, ips, hn, sg_mul_self, sq_abs]; ring
  have hval : ∀ x y, Φ |c x| |c y| (sg (c x) * sg (c y) * (ip n (A x) (A y) + c x * c y))
      = ∑ i, f i (u x) * f i (u y) := fun x y => by
    rw [← h, show u x = ((u x).1, (u x).2) from rfl, show u y = ((u y).1, (u y).2) from rfl,
      hΦ _ _ _ _ (hnn x) (hnn y)]
    congr 1
    simp only [u, ips]
    rw [← sg_mul (c x), ← sg_mul (c y)]
    ring
  have hball : ∀ x, u x ∈ Metric.closedBall (0 : ℝ × (Fin n → ℝ)) 1 := fun x => by
    have h1 := hnn x
    have h2 : (u x).1 ^ 2 ≤ 1 := by
      have : 0 ≤ ip n (u x).2 (u x).2 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((sq_le_one_iff_abs_le_one _).1 h2)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    refine (sq_le_one_iff_abs_le_one _).1 ?_
    have : (u x).2 i * (u x).2 i ≤ ip n (u x).2 (u x).2 :=
      Finset.single_le_sum (f := fun i => (u x).2 i * (u x).2 i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (u x).1]
  have hbd : ∀ i, ∃ C, ∀ v ∈ Metric.closedBall (0 : ℝ × (Fin n → ℝ)) 1, ‖f i v‖ ≤ C := fun i =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (hf i).continuousOn
  choose B hB using hbd
  have := integral_sos_nonneg μ (fun i x => f i (u x)) (∑ i, |B i|)
    (fun i => (hf i).measurable.comp hu)
    (fun i x => ((hB i _ (hball x)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  simpa only [← hval] using this

theorem kernel_integral_nonneg (μ : Measure (Sp (n + 1))) [IsProbabilityMeasure μ]
    (Φ : ℝ → ℝ → ℝ → ℝ)
    {K : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) → ℝ} (hK : SOS K)
    (hΦ : ∀ a b p q, ip n p p = 1 - a ^ 2 → ip n q q = 1 - b ^ 2 →
      K (a, p) (b, q) = Φ a b (ip n p q + a * b)) (z : Sp (n + 1)) :
    0 ≤ ∫ x : Sp (n + 1), ∫ y : Sp (n + 1),
      Φ |inner ℝ (x : Eu (n + 1)) z| |inner ℝ (y : Eu (n + 1)) z|
        (sg (inner ℝ (x : Eu (n + 1)) z) * sg (inner ℝ (y : Eu (n + 1)) z)
          * inner ℝ (x : Eu (n + 1)) y) ∂μ ∂μ := by
  have nz : ∀ x : Sp (n + 1), ‖(x : Eu (n + 1))‖ = 1 := fun x => by simp
  obtain ⟨A, hA, hip⟩ := exists_coords (z : Eu (n + 1)) (nz z)
  have hc : Continuous fun x : Sp (n + 1) => inner ℝ (x : Eu (n + 1)) (z : Eu (n + 1)) :=
    continuous_subtype_val.inner continuous_const
  have := kernel_integral_abstract μ Φ hK hΦ (A := fun x : Sp (n + 1) => A x) hc.measurable
    (hA.comp continuous_subtype_val).measurable (fun x => by
      rw [hip, real_inner_self_eq_norm_sq, nz]; ring)
  simpa only [hip, sub_add_cancel] using this

end PFrameR3P7
