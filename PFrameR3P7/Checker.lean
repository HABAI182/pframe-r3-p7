module

/-!
# Integer certificate checker (core Lean only)

Polynomials in three variables are nested coefficient lists.  All operations are generic in the
coefficient type; soundness is proved in `PFrameR3P7.CheckerSound`.
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type}

noncomputable section

/-- strict evaluation of an integer -/
def seqI (x : Int) (f : Int → α) : α :=
  Int.rec (motive := fun _ => α)
    (fun n => Nat.rec (motive := fun _ => α) (f (.ofNat 0)) (fun n _ => f (.ofNat (Nat.succ n))) n)
    (fun n => Nat.rec (motive := fun _ => α) (f (.negSucc 0)) (fun n _ => f (.negSucc (Nat.succ n))) n)
    x
/-- strict evaluation of a natural number -/
def seqN (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x
/-- integer difference of natural numbers -/
def sn (m n : Nat) : Int :=
  cond (Nat.ble n m) (.ofNat (Nat.sub m n)) (.negSucc (Nat.sub (Nat.sub n m) 1))
/-- negated natural number -/
def nn (k : Nat) : Int := cond (Nat.beq k 0) (.ofNat 0) (.negSucc (Nat.sub k 1))
def zadd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => .ofNat (Nat.add m n)) (fun n => sn m (Nat.succ n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => sn n (Nat.succ m))
      (fun n => .negSucc (Nat.succ (Nat.add m n))) b) a
def zmul (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => .ofNat (Nat.mul m n)) (fun n => nn (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => nn (Nat.mul (Nat.succ m) n))
      (fun n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
def nonneg (a : Int) : Bool := match a with | .ofNat _ => true | .negSucc _ => false
def pos (a : Int) : Bool := match a with | .ofNat (_ + 1) => true | _ => false
/-- floor division by a natural number -/
def fdiv (n : Int) (b : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun a => .ofNat (Nat.div a b)) (fun a => .negSucc (Nat.div a b)) n
def consI (x : Int) (l : List Int) : List Int := seqI x (fun y => y :: l)

section generic
variable (sq : α → List α → List α) (add : α → α → α) (mc : α → α) (sk : Nat → α → α) (M : Nat)

def smap (sb : β → List β → List β) (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ ih => sb (f a) ih) l
def ladd (p : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun q => q)
    (fun a p ih q => List.rec (motive := fun _ => List α) (a :: p) (fun b q _ => sq (add a b) (ih q)) q) p
def go (prev : α) (q : List α) : List α :=
  List.rec (motive := fun _ => α → List α) (fun prev => sq prev [])
    (fun x _ ih prev => sq (add prev (mc x)) (ih x)) q prev
def hor (p : List α) : Nat × List α :=
  List.rec (motive := fun _ => Nat × List α) (1, [])
    (fun a _ ih => Prod.rec (motive := fun _ => Nat × List α)
      (fun k q => seqN (Nat.mul k M) fun k' => (k', go sq add mc (sk k a) q)) ih) p

theorem smap_nil (sb : β → List β → List β) (f : α → β) : smap sb f [] = [] := rfl
theorem smap_cons (sb : β → List β → List β) (f : α → β) (a : α) (l : List α) :
    smap sb f (a :: l) = sb (f a) (smap sb f l) := rfl
theorem ladd_nil (q : List α) : ladd sq add [] q = q := rfl
theorem ladd_cons_nil (a : α) (p : List α) : ladd sq add (a :: p) [] = a :: p := rfl
theorem ladd_cons_cons (a b : α) (p q : List α) :
    ladd sq add (a :: p) (b :: q) = sq (add a b) (ladd sq add p q) := rfl
theorem go_nil (a : α) : go sq add mc a [] = sq a [] := rfl
theorem go_cons (a x : α) (q : List α) :
    go sq add mc a (x :: q) = sq (add a (mc x)) (go sq add mc x q) := rfl
theorem hor_nil : hor sq add mc sk M [] = (1, []) := rfl
theorem hor_cons (a : α) (p : List α) : hor sq add mc sk M (a :: p) =
    seqN ((hor sq add mc sk M p).1 * M) fun k' =>
      (k', go sq add mc (sk (hor sq add mc sk M p).1 a) (hor sq add mc sk M p).2) := rfl
def aff (dv : Nat → Nat → α → α) (p : List α) : List α :=
  match hor sq add mc sk M p with
  | (k, q) => smap sq (dv M k) q
end generic

abbrev P1 := List Int
abbrev P2 := List P1
abbrev P3 := List P2

def isk (k : Nat) (a : Int) : Int := zmul (.ofNat k) a
def idv (M k : Nat) (x : Int) : Int := fdiv (zmul (.ofNat M) x) k
def add1 : P1 → P1 → P1 := ladd consI zadd
def add2 : P2 → P2 → P2 := ladd List.cons add1
def add3 : P3 → P3 → P3 := ladd List.cons add2
def mul1 (c : Int) : P1 → P1 := smap consI (zmul c)
def mul2 (c : Int) : P2 → P2 := smap List.cons (mul1 c)
def mul3 (c : Int) : P3 → P3 := smap List.cons (mul2 c)
def dv1 (M k : Nat) : P1 → P1 := smap consI (idv M k)
def dv2 (M k : Nat) : P2 → P2 := smap List.cons (dv1 M k)
def aff1 (C : Int) (M : Nat) : P1 → P1 := aff consI zadd (zmul C) isk M idv
def aff2 (C : Int) (M : Nat) : P2 → P2 :=
  aff List.cons add1 (mul1 C) (fun k => mul1 (Int.ofNat k)) M dv1
def ax0 (C : Int) (M : Nat) : P3 → P3 :=
  aff List.cons add2 (mul2 C) (fun k => mul2 (Int.ofNat k)) M dv2
def ax1 (C : Int) (M : Nat) : P3 → P3 := smap List.cons (aff2 C M)
def ax2 (C : Int) (M : Nat) : P3 → P3 := smap List.cons (smap List.cons (aff1 C M))

def lsum (f : α → Nat) (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_nil (f : α → Nat) : lsum f [] = 0 := rfl
theorem lsum_cons (f : α → Nat) (a : α) (l : List α) : lsum f (a :: l) = f a + lsum f l := rfl
def cnt3 : P3 → Nat := lsum (lsum (lsum fun _ => 1))
def sa1 : P1 → Nat := lsum Int.natAbs
def sa2 : P2 → Nat := lsum sa1
def sa3 : P3 → Nat := lsum sa2

def keep1 : Nat → P1 → P1
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: p => a :: keep1 n p
def lost1 : Nat → P1 → Nat
  | 0, p => sa1 p
  | _ + 1, [] => 0
  | n + 1, _ :: p => lost1 n p
def keep2 : Nat → P2 → P2
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: p => keep1 (n + 1) a :: keep2 n p
def lost2 : Nat → P2 → Nat
  | 0, p => sa2 p
  | _ + 1, [] => 0
  | n + 1, a :: p => lost1 (n + 1) a + lost2 n p
def keep3 : Nat → P3 → P3
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: p => keep2 (n + 1) a :: keep3 n p
def lost3 : Nat → P3 → Nat
  | 0, p => sa3 p
  | _ + 1, [] => 0
  | n + 1, a :: p => lost2 (n + 1) a + lost3 n p

/-- `p = a + ξ * tail` -/
def hd (z : α) : List α → α | [] => z | a :: _ => a
def tl : List α → List α | [] => [] | _ :: l => l

/-- the ten coefficients of order at most two, and the absolute sum of the others -/
structure Low where
  (a g0 g1 g2 h00 h11 h22 h01 h02 h12 : Int) (rest : Nat)

def low (p : P3) : Low :=
  let p0 := hd [] p; let p1 := hd [] (tl p); let p2 := hd [] (tl (tl p))
  let p00 := hd [] p0; let p01 := hd [] (tl p0); let p02 := hd [] (tl (tl p0))
  let p10 := hd [] p1; let p11 := hd [] (tl p1); let p20 := hd [] p2
  { a := hd 0 p00, g2 := hd 0 (tl p00), h22 := hd 0 (tl (tl p00))
    g1 := hd 0 p01, h12 := hd 0 (tl p01), h11 := hd 0 p02
    g0 := hd 0 p10, h02 := hd 0 (tl p10), h01 := hd 0 p11, h00 := hd 0 p20
    rest := sa1 (tl (tl (tl p00))) + (sa1 (tl (tl p01)) + (sa1 (tl p02) + (sa2 (tl (tl (tl p0)))
      + (sa1 (tl (tl p10)) + (sa1 (tl p11) + (sa2 (tl (tl p1)) + (sa1 (tl p20) + (sa2 (tl p2)
      + sa3 (tl (tl (tl p))))))))))) }

def isub (a b : Int) : Int := Int.sub a b
def sqi (a : Int) : Int := Int.mul a a
def nab (a : Int) : Int := Int.ofNat a.natAbs

/-- positive definiteness of the matrix `[[2a, d, e], [d, 2b, f], [e, f, 2c]]` -/
def pd (a b c d e f : Int) : Bool :=
  pos a && pos (isub (4 * (a * b)) (d * d)) &&
  pos (4 * (a * (b * c)) + d * (e * f) - a * (f * f) - b * (e * e) - c * (d * d))

/-- lower bound of a quadratic polynomial plus a remainder by convexity at the point `X / 1024` -/
def quadOK (l : Low) (E : Nat) (X0 X1 X2 : Int) (d : Nat) : Bool :=
  seqI (l.h00 + d) fun a => seqI (l.h11 + d) fun b => seqI (l.h22 + d) fun c =>
  pd a b c l.h01 l.h02 l.h12 &&
  (seqI (1024 * l.g0 + (2 * (a * X0) + (l.h01 * X1 + l.h02 * X2))) fun G0 =>
   seqI (1024 * l.g1 + (2 * (b * X1) + (l.h01 * X0 + l.h12 * X2))) fun G1 =>
   seqI (1024 * l.g2 + (2 * (c * X2) + (l.h02 * X0 + l.h12 * X1))) fun G2 =>
   nonneg (1048576 * (l.a - Int.ofNat (3 * d + l.rest + E))
     - (a * (X0 * X0) + b * (X1 * X1) + c * (X2 * X2)
        + l.h01 * (X0 * X1) + l.h02 * (X0 * X2) + l.h12 * (X1 * X2))
     - 1024 * (nab G0 + nab G1 + nab G2)))

/-- multiplication by the affine form `m0 + m1 ξ0 + m2 ξ1 + m3 ξ2` -/
def mulLin (m0 m1 m2 m3 : Int) (q : P3) : P3 :=
  add3 (mul3 m0 q) (add3 ([] :: mul3 m1 q)
    (add3 (smap List.cons (fun r => [] :: r) (mul3 m2 q))
      (smap List.cons (smap List.cons (fun r => 0 :: r)) (mul3 m3 q))))

inductive Tr where
  | pos | out | ord0 | ord1
  | con (i : Nat)
  | quad (X0 X1 X2 d : Nat)
  | mul (m0 m1 m2 m3 X0 X1 X2 d : Nat)
  | sp (ax : Nat) (l r : Tr)
  | cut (n : Nat) (t : Tr)

structure St where
  (P : P3) (E : Nat) (Q : P3) (F : Nat) (C0 C1 C2 : Int) (M0 M1 M2 : Nat)

def mkSt (P : P3) (E : Nat) (Q : P3) (F : Nat) (C0 C1 C2 : Int) (M0 M1 M2 : Nat)
    (f : St → Bool) : Bool :=
  seqN E fun E => seqN F fun F => seqI C0 fun C0 => seqI C1 fun C1 => seqI C2 fun C2 =>
  seqN M0 fun M0 => seqN M1 fun M1 => seqN M2 fun M2 => f ⟨P, E, Q, F, C0, C1, C2, M0, M1, M2⟩

def child (s : St) (ax : Nat) (σ : Int) (f : St → Bool) : Bool :=
  match ax with
  | 0 => mkSt (ax0 σ 2 s.P) (s.E + cnt3 (ax0 σ 2 s.P)) (ax0 σ 2 s.Q) (s.F + cnt3 (ax0 σ 2 s.Q))
      (2 * s.C0 + σ) s.C1 s.C2 (2 * s.M0) s.M1 s.M2 f
  | 1 => mkSt (ax1 σ 2 s.P) (s.E + cnt3 (ax1 σ 2 s.P)) (ax1 σ 2 s.Q) (s.F + cnt3 (ax1 σ 2 s.Q))
      s.C0 (2 * s.C1 + σ) s.C2 s.M0 (2 * s.M1) s.M2 f
  | _ => mkSt (ax2 σ 2 s.P) (s.E + cnt3 (ax2 σ 2 s.P)) (ax2 σ 2 s.Q) (s.F + cnt3 (ax2 σ 2 s.Q))
      s.C0 s.C1 (2 * s.C2 + σ) s.M0 s.M1 (2 * s.M2) f

/-- a box `lo i ≤ 2^26 x i ≤ hi i` -/
structure Bx where
  (l0 l1 l2 h0 h1 h2 : Int)

def inside (C : Int) (M : Nat) (l h : Int) : Bool :=
  nonneg (67108864 * (C - 1) - l * M) && nonneg (h * M - 67108864 * (C + 1))
def conOK (s : St) (b : Bx) : Bool :=
  inside s.C0 s.M0 b.l0 b.h0 && (inside s.C1 s.M1 b.l1 b.h1 && inside s.C2 s.M2 b.l2 b.h2)
def ordOK (C : Int) (M : Nat) (C' : Int) (M' : Nat) : Bool :=
  nonneg ((C - 1) * M' - (C' + 1) * M) && pos (M - (C - 1))

def bi (n b : Nat) : Int := Int.sub (Int.ofNat n) (Int.ofNat b)
def bm (n : Nat) : Int := bi n 1099511627776

def chk (bs : List Bx) : Tr → St → Bool
  | .pos, s => nonneg (hd 0 (hd [] (hd [] s.P)) - Int.ofNat (sa3 (s.P) + s.E)
      + nab (hd 0 (hd [] (hd [] s.P))))
  | .out, s => pos (Int.neg (hd 0 (hd [] (hd [] s.Q))) - Int.ofNat (sa3 (s.Q) + s.F)
      + nab (hd 0 (hd [] (hd [] s.Q))))
  | .ord0, s => ordOK s.C0 s.M0 s.C1 s.M1
  | .ord1, s => ordOK s.C1 s.M1 s.C2 s.M2
  | .con i, s => match bs[i]? with | none => false | some b => conOK s b
  | .quad X0 X1 X2 d, s => quadOK (low s.P) s.E (bi X0 1024) (bi X1 1024) (bi X2 1024) d
  | .mul m0 m1 m2 m3 X0 X1 X2 d, s =>
      nonneg (Int.ofNat m0 - (nab (bm m1) + nab (bm m2) + nab (bm m3))) &&
      quadOK (low (add3 (mul3 1099511627776 s.P)
          (mulLin (Int.neg (Int.ofNat m0)) (bm m1) (bm m2) (bm m3) s.Q)))
        (1099511627776 * s.E + 2 * m0 * s.F) (bi X0 1024) (bi X1 1024) (bi X2 1024) d
  | .sp ax l r, s => child s ax (-1) (chk bs l) && child s ax 1 (chk bs r)
  | .cut n t, s => mkSt (keep3 n s.P) (s.E + lost3 n s.P) s.Q s.F s.C0 s.C1 s.C2 s.M0 s.M1 s.M2
      (chk bs t)

/-- start of the search on the cell with centre `(C0 / M0, C1 / M1, C2 / M2)` -/
def start (R D : P3) (E : Nat) (C0 : Int) (M0 : Nat) (C1 : Int) (M1 : Nat) (C2 : Int) (M2 : Nat)
    (f : St → Bool) : Bool :=
  let P0 := ax0 C0 M0 R
  let P1 := ax1 C1 M1 P0
  let P := ax2 C2 M2 P1
  let Q0 := ax0 C0 M0 D
  let Q1 := ax1 C1 M1 Q0
  let Q := ax2 C2 M2 Q1
  mkSt P (E + cnt3 P0 + cnt3 P1 + cnt3 P) Q (cnt3 Q0 + cnt3 Q1 + cnt3 Q) C0 C1 C2 M0 M1 M2 f

end

end PFrameR3P7.Chk
