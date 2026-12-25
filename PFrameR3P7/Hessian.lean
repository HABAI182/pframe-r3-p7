module

public import PFrameR3P7.SlackExact

/-!
# Integer second order test on the box of a contact (core Lean only)

The rounded slack polynomial, minus the multiplier times the Gram determinant, is shifted exactly to
the box `|M x - C| ≤ 1`; its second derivatives are bounded by the absolute sums of coefficients.
Soundness is proved in `PFrameR3P7.ContactSound`.
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type}

noncomputable section

/-- full evaluation of integer polynomials -/
def fi1 (p : P1) : (P1 → β) → β :=
  List.rec (motive := fun _ => (P1 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => seqI a fun y => k (y :: l)) p
def fi2 (p : P2) : (P2 → β) → β :=
  List.rec (motive := fun _ => (P2 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => fi1 a fun a' => k (a' :: l)) p
def fi3 (p : P3) : (P3 → β) → β :=
  List.rec (motive := fun _ => (P3 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => fi2 a fun a' => k (a' :: l)) p

section shift
variable (sq : α → List α → List α) (add : α → α → α) (mc : α → α) (sk : Nat → α → α) (z : α)
/-- `M^n p((C + t) / M)` for a polynomial of degree at most `n` -/
def shN (M n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun p => [hd z p])
    (fun n ih p => go sq add mc (sk (Nat.pow M (Nat.succ n)) (hd z p)) (ih (tl p))) n
end shift
def sh0 (C : Int) (M : Nat) : P3 → P3 :=
  shN List.cons add2 (mul2 C) (fun k => mul2 (.ofNat k)) [] M 16
def sh1 (C : Int) (M : Nat) : P3 → P3 :=
  smap List.cons (shN List.cons add1 (mul1 C) (fun k => mul1 (.ofNat k)) [] M 16)
def sh2 (C : Int) (M : Nat) : P3 → P3 :=
  smap List.cons (smap List.cons (shN consI zadd (zmul C) isk 0 M 16))

/-- constant coefficient, and a bound for the distance to it on the cube increased by `e` -/
def ent (e : Nat) (q : P3) (f : Int → Nat → Bool) : Bool :=
  seqI (hd 0 (hd [] (hd [] q))) fun a => seqN (Nat.sub (Nat.add (sa3 q) e) a.natAbs) fun r => f a r

/-- the box `l ≤ 2^26 x ≤ h` lies in `|M x - C| ≤ 1` -/
def bxOK (C : Int) (M : Nat) (l h : Int) : Bool :=
  nonneg (M * l - 67108864 * (C - 1)) && nonneg (67108864 * (C + 1) - M * h)
/-- the multiplier is nonnegative on the box -/
def muOK (c : Ct) : Bool :=
  nonneg ((c.n0 - 1) * (c.M0 * (c.M1 * c.M2)) + (c.l0 * c.C0 - c.l0.natAbs) * (c.M1 * c.M2)
    + (c.l1 * c.C1 - c.l1.natAbs) * (c.M0 * c.M2) + (c.l2 * c.C2 - c.l2.natAbs) * (c.M0 * c.M1))
def lin0 (c : Ct) : Bool := iz0 c.n0 && (iz0 c.l0 && (iz0 c.l1 && iz0 c.l2))
/-- rounded slack minus multiplier times Gram determinant -/
def lagr (R : P3) (neg : Bool) (c : Ct) : P3 :=
  add3 R (mulLin (-c.n0) (-c.l0) (-c.l1) (-c.l2) (Di neg))

/-- convexity on the box -/
def cvxOK (e : Nat) (W : P3) : Bool :=
  fi3 (dD0 consI isk W) fun A => fi3 (dD1 consI isk W) fun B => fi3 (dD2 consI isk W) fun C =>
  ent e (dD0 consI isk A) fun a00 r00 => ent e (dD1 consI isk A) fun a01 r01 =>
  ent e (dD2 consI isk A) fun a02 r02 => ent e (dD1 consI isk B) fun a11 r11 =>
  ent e (dD2 consI isk B) fun a12 r12 => ent e (dD2 consI isk C) fun a22 r22 =>
  seqI (a00 - Int.ofNat (r00 + (r01 + r02))) fun a => seqI (a11 - Int.ofNat (r01 + (r11 + r12)))
    fun b => seqI (a22 - Int.ofNat (r02 + (r12 + r22))) fun c =>
  pd a b c (2 * a01) (2 * a02) (2 * a12)
/-- all first-order derivatives are nonpositive on the box -/
def decOK (e : Nat) (W : P3) : Bool :=
  ent e (dD0 consI isk W) (fun a r => nonneg (-a - Int.ofNat r)) &&
  (ent e (dD1 consI isk W) (fun a r => nonneg (-a - Int.ofNat r)) &&
    ent e (dD2 consI isk W) (fun a r => nonneg (-a - Int.ofNat r)))

/-- second order test for one contact of type `t` (`0`: interior, `1`: coplanar, else corner) -/
def hesOK (R : P3) (neg : Bool) (t : Nat) (c : Ct) (b : Bx) : Bool :=
  (bxOK c.C0 c.M0 b.l0 b.h0 && (bxOK c.C1 c.M1 b.l1 b.h1 && bxOK c.C2 c.M2 b.l2 b.h2)) &&
  (cond (Nat.beq t 1) (muOK c) (lin0 c) &&
  (fit3 16 (lagr R neg c) && fi3 (sh0 c.C0 c.M0 (lagr R neg c)) fun W =>
    fi3 (sh1 c.C1 c.M1 W) fun W => fi3 (sh2 c.C2 c.M2 W) fun W =>
    seqN (Nat.pow (c.M0 * (c.M1 * c.M2)) 16) fun K =>
      cond (Nat.ble t 1) (cvxOK (K * 1419859) W) (decOK (K * 83521) W)))

/-- second order tests for a list of contacts and the corresponding boxes -/
def hesAll (R : P3) (neg : Bool) (l : List (Nat × Ct)) : List Bx → Bool :=
  List.rec (motive := fun _ => List Bx → Bool) (fun bs => bs.isEmpty)
    (fun c _ ih bs => match bs with
      | [] => false
      | b :: bs => hesOK R neg c.1 c.2 b && ih bs) l

end

end PFrameR3P7.Chk
