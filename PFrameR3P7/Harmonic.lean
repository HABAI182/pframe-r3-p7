module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-!
# Zonal kernels are finite sums of squares

`Z2 k t w` is the degree `k` zonal kernel of `ℝ^2` as a polynomial in `t = ⟨x, y⟩` and
`w = |x|² |y|²`.  It is `Re(u^k) Re(v^k) + Im(u^k) Im(v^k)` for `x = u`, `y = v` in the
complex plane.
Every identity is checked by `ring`.
-/

@[expose] public section

namespace PFrameR3P7

/-- normalised zonal kernels of `ℝ^2` in `t = ⟨x, y⟩`, `w = |x|² |y|²` -/
noncomputable def Z2 : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => (1)
  | 1, t, _ => (1)*t^1
  | 2, t, w => (2)*t^2 + (-1)*w^1
  | 3, t, w => (4)*t^3 + (-3)*t^1*w^1
  | 4, t, w => (8)*t^4 + (-8)*t^2*w^1 + (1)*w^2
  | 5, t, w => (16)*t^5 + (-20)*t^3*w^1 + (5)*t^1*w^2
  | 6, t, w => (32)*t^6 + (-48)*t^4*w^1 + (18)*t^2*w^2 + (-1)*w^3
  | 7, t, w => (64)*t^7 + (-112)*t^5*w^1 + (56)*t^3*w^2 + (-7)*t^1*w^3
  | _, _, _ => 0

/-- finite sum-of-squares representation of a kernel by continuous functions -/
def SOS {X : Type*} [TopologicalSpace X] (K : X → X → ℝ) : Prop :=
  ∃ (N : ℕ) (f : Fin N → X → ℝ), (∀ i, Continuous (f i)) ∧ ∀ x y, K x y = ∑ i, f i x * f i y

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem SOS.zero : SOS (fun _ _ : X => 0) := ⟨0, fun _ _ => 0, fun _ => continuous_const, by simp⟩

theorem SOS.add {K L : X → X → ℝ} (hK : SOS K) (hL : SOS L) : SOS fun x y => K x y + L x y := by
  obtain ⟨N, f, hf, h⟩ := hK
  obtain ⟨N', g, hg, h'⟩ := hL
  refine ⟨N + N', Fin.append f g, fun i => ?_, fun x y => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hf i
    · simpa using hg i
  · simp [Fin.sum_univ_add, h, h']

theorem SOS.smul {K : X → X → ℝ} (hK : SOS K) {c : ℝ} (hc : 0 ≤ c) {g : X → ℝ} (hg : Continuous g)
    :
    SOS fun x y => c * (g x * g y) * K x y := by
  obtain ⟨N, f, hf, h⟩ := hK
  refine ⟨N, fun i x => √c * g x * f i x, fun i => by have := hf i; fun_prop, fun x y => ?_⟩
  simp only [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination -(g x * g y * f i x * f i y) * Real.mul_self_sqrt hc

theorem SOS.comp {K : Y → Y → ℝ} (hK : SOS K) {u : X → Y} (hu : Continuous u) :
    SOS fun x y => K (u x) (u y) := by
  obtain ⟨N, f, hf, h⟩ := hK
  exact ⟨N, fun i x => f i (u x), fun i => (hf i).comp hu, fun x y => h _ _⟩

theorem SOS.congr {K L : X → X → ℝ} (hK : SOS K) (h : ∀ x y, L x y = K x y) : SOS L := by
  obtain ⟨N, f, hf, h'⟩ := hK
  exact ⟨N, f, hf, fun x y => (h x y).trans (h' x y)⟩
end

/-- the standard inner product of `ℝ^n` -/
def ip (n : ℕ) (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

theorem ip_succ (n : ℕ) (x y : Fin (n + 1) → ℝ) :
    ip (n + 1) x y = x 0 * y 0 + ip n (fun i => x i.succ) (fun i => y i.succ) := by
  simp [ip, Fin.sum_univ_succ]

theorem continuous_ip_self (n : ℕ) : Continuous fun x : Fin n → ℝ => ip n x x := by
  unfold ip; fun_prop

theorem sos2 (k : ℕ) : SOS fun x y : Fin 2 → ℝ => Z2 k (ip 2 x y) (ip 2 x x * ip 2 y y) := by
  match k with
  | 0 => exact ⟨2, ![fun x => (1), fun x => 0],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 1 => exact ⟨2, ![fun x => (1)*(x 0)^1, fun x => (1)*(x 1)^1],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 2 => exact ⟨2, ![fun x => (1)*(x 0)^2 + (-1)*(x 1)^2, fun x => (2)*(x 0)^1*(x 1)^1],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 3 => exact ⟨2, ![fun x => (1)*(x 0)^3 + (-3)*(x 0)^1*(x 1)^2, fun x => (3)*(x 0)^2*(x 1)^1 +
      (-1)*(x 1)^3],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 4 => exact ⟨2, ![fun x => (1)*(x 0)^4 + (-6)*(x 0)^2*(x 1)^2 + (1)*(x 1)^4, fun x => (4)*(x
      0)^3*(x 1)^1 + (-4)*(x 0)^1*(x 1)^3],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 5 => exact ⟨2, ![fun x => (1)*(x 0)^5 + (-10)*(x 0)^3*(x 1)^2 + (5)*(x 0)^1*(x 1)^4, fun x =>
      (5)*(x 0)^4*(x 1)^1 + (-10)*(x 0)^2*(x 1)^3 + (1)*(x 1)^5],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 6 => exact ⟨2, ![fun x => (1)*(x 0)^6 + (-15)*(x 0)^4*(x 1)^2 + (15)*(x 0)^2*(x 1)^4 +
      (-1)*(x 1)^6, fun x => (6)*(x 0)^5*(x 1)^1 + (-20)*(x 0)^3*(x 1)^3 + (6)*(x 0)^1*(x 1)^5],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | 7 => exact ⟨2, ![fun x => (1)*(x 0)^7 + (-21)*(x 0)^5*(x 1)^2 + (35)*(x 0)^3*(x 1)^4 +
      (-7)*(x 0)^1*(x 1)^6, fun x => (7)*(x 0)^6*(x 1)^1 + (-35)*(x 0)^4*(x 1)^3 + (21)*(x
      0)^2*(x 1)^5 + (-1)*(x 1)^7],
      by
        intro i
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
           fun_prop),
      by
        intro x y
        simp only [Z2, ip, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring⟩
  | n + 8 => exact SOS.zero.congr fun x y => rfl

end PFrameR3P7
