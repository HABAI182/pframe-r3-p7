module

public import PFrameR3P7.Checker

/-!
# Exact slack polynomial and contact checks over `ℤ[β]`, `β⁴ = 150 β² - 1125` (core Lean only)

Here `β = 15 α = √(75 + 30 √5)`.  A polynomial in `(t, a, b)` is a nested list with `t` outermost.
Soundness is proved in `PFrameR3P7.SlackSound` and `PFrameR3P7.ContactSound`.
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type}

noncomputable section

/-- `a + b β + c β² + d β³` -/
structure Zr where
  (a b c d : Int)
abbrev Q1 := List Zr
abbrev Q2 := List Q1
abbrev Q3 := List Q2

def z0 : Zr := ⟨.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0⟩
/-- strict evaluation of a ring element -/
def zf (x : Zr) (f : Zr → α) : α :=
  Zr.rec (motive := fun _ => α)
    (fun a b c d => seqI a fun a => seqI b fun b => seqI c fun c => seqI d fun d => f ⟨a, b, c, d⟩) x
def zcons (x : Zr) (l : Q1) : Q1 := zf x fun y => y :: l
def zradd (x y : Zr) : Zr := ⟨zadd x.a y.a, zadd x.b y.b, zadd x.c y.c, zadd x.d y.d⟩
/-- multiplication in `ℤ[β]` -/
def zrmul (x y : Zr) : Zr :=
  seqI (zadd (zmul x.b y.d) (zadd (zmul x.c y.c) (zmul x.d y.b))) fun s4 =>
  seqI (zadd (zmul x.c y.d) (zmul x.d y.c)) fun s5 => seqI (zmul x.d y.d) fun s6 =>
  ⟨zadd (zmul x.a y.a) (zadd (zmul (-1125) s4) (zmul (-168750) s6)),
    zadd (zadd (zmul x.a y.b) (zmul x.b y.a)) (zmul (-1125) s5),
    zadd (zadd (zmul x.a y.c) (zadd (zmul x.b y.b) (zmul x.c y.a)))
      (zadd (zmul 150 s4) (zmul 21375 s6)),
    zadd (zadd (zadd (zmul x.a y.d) (zmul x.b y.c)) (zadd (zmul x.c y.b) (zmul x.d y.a)))
      (zmul 150 s5)⟩
def zrsc (c : Int) (x : Zr) : Zr := ⟨zmul c x.a, zmul c x.b, zmul c x.c, zmul c x.d⟩
def iz0 (x : Int) : Bool := match x with | .ofNat 0 => true | _ => false
def isq (x : Zr) : Bool := iz0 x.b && (iz0 x.c && iz0 x.d)
def isz (x : Zr) : Bool := iz0 x.a && isq x
def qa1 : Q1 → Q1 → Q1 := ladd zcons zradd
def qa2 : Q2 → Q2 → Q2 := ladd List.cons qa1
def qa3 : Q3 → Q3 → Q3 := ladd List.cons qa2
def qs1 (c : Int) : Q1 → Q1 := smap zcons (zrsc c)
def qs2 (c : Int) : Q2 → Q2 := smap List.cons (qs1 c)
def qs3 (c : Int) : Q3 → Q3 := smap List.cons (qs2 c)
/-- multiplication by a ring element, with shortcuts for zero and for integers -/
def qm1 (c : Zr) (p : Q1) : Q1 :=
  cond (isq c) (cond (iz0 c.a) [] (qs1 c.a p)) (smap zcons (zrmul c) p)

/-- full evaluation in one variable -/
def fr1 (p : Q1) : (Q1 → β) → β :=
  List.rec (motive := fun _ => (Q1 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => zf a fun y => k (y :: l)) p
/-- full evaluation in two variables -/
def fr2 (p : Q2) : (Q2 → β) → β :=
  List.rec (motive := fun _ => (Q2 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => fr1 a fun a' => k (a' :: l)) p
/-- full evaluation in three variables -/
def fr3 (p : Q3) : (Q3 → β) → β :=
  List.rec (motive := fun _ => (Q3 → β) → β) (fun k => k [])
    (fun a _ ih k => ih fun l => fr2 a fun a' => k (a' :: l)) p

/-! ### Blocks -/

/-- weighted square `w q(a) q(b)` with `q = ∑ u_i p_i` for the polynomials `p_i` of the block -/
structure Sq where
  (w : Zr) (u : List Int)
def outer (s : Sq) : Q2 :=
  smap List.cons (fun x => cond (iz0 x) [] (smap zcons (fun y => zrsc (zmul x y) s.w) s.u)) s.u
/-- the matrix of a list of squares in the coordinates `u` -/
def gram (l : List Sq) : Q2 :=
  List.rec (motive := fun _ => Q2) [] (fun s _ ih => qa2 (outer s) ih) l
/-- `∑ r_j p_j` -/
def comb (r : Q1) : List Q1 → Q1 :=
  List.rec (motive := fun _ => List Q1 → Q1) (fun _ => [])
    (fun x _ ih P => match P with | [] => [] | p :: P => qa1 (qm1 x p) (ih P)) r
/-- `∑ p_i(a) R_i(b)` -/
def outs (P : List Q1) : Q2 → Q2 :=
  List.rec (motive := fun _ => Q2 → Q2) (fun _ => [])
    (fun p _ ih R => match R with
      | [] => [] | r :: R => qa2 (smap List.cons (fun x => qm1 x r) p) (ih R)) P
def gramP (P : List Q1) (l : List Sq) : Q2 :=
  fr2 (gram l) fun B => fr2 (smap List.cons (fun r => comb r P) B) fun R => outs P R

/-- multiplication by a power of the variable -/
def pad (z : α) (n : Nat) (l : List α) : List α :=
  Nat.rec (motive := fun _ => List α) l (fun _ ih => z :: ih) n
/-- the monomial `c a^i b^j t^l` -/
structure Tm where
  (c : Int) (i j l : Nat)
/-- sign of `(-1)^l` in the negative sector -/
def sgc (neg : Bool) (l : Nat) (c : Int) : Int :=
  cond (neg && Nat.beq (Nat.mod l 2) 1) (zmul (.negSucc 0) c) c
def tmQ (neg : Bool) (e : Nat) (M : Q2) (t : Tm) : Q3 :=
  pad [] t.l [pad [] (t.i + e)
    (smap List.cons (fun r => pad z0 (t.j + e) (qs1 (sgc neg t.l t.c) r)) M)]
def tmsQ (neg : Bool) (e : Nat) (M : Q2) (l : List Tm) : Q3 :=
  List.rec (motive := fun _ => Q3) [] (fun t _ ih => qa3 (tmQ neg e M t) ih) l
/-- one block: parity, monomials of the zonal polynomial, polynomials, weighted squares -/
structure Blk where
  (e : Nat) (tm : List Tm) (P : List Q1) (sq : List Sq)
def ker (neg : Bool) (l : List Blk) : Q3 :=
  List.rec (motive := fun _ => Q3) []
    (fun b _ ih => fr2 (gramP b.P b.sq) fun M => qa3 (tmsQ neg b.e M b.tm) ih) l

/-- cyclic rotation of the variables -/
def mrg (z : α) (p : List α) : List (List α) → List (List α) :=
  List.rec (motive := fun _ => List (List α) → List (List α))
    (fun q => smap List.cons (fun r => z :: r) q)
    (fun a _ ih q => List.rec (motive := fun _ => List (List α)) ([a] :: ih [])
      (fun r q _ => (a :: r) :: ih q) q) p
def mrg2 (p : Q2) : List Q2 → List Q2 :=
  List.rec (motive := fun _ => List Q2 → List Q2) (fun q => smap List.cons (mrg z0 []) q)
    (fun a _ ih q => List.rec (motive := fun _ => List Q2) (mrg z0 a [] :: ih [])
      (fun r q _ => mrg z0 a r :: ih q) q) p
def rot (p : Q3) : Q3 := List.rec (motive := fun _ => Q3) [] (fun a _ ih => mrg2 a ih) p

/-- `d (x^7 + y^7 + z^7) + l` -/
def pow7 (d : Int) (l : Zr) : Q3 :=
  [[[l, z0, z0, z0, z0, z0, z0, ⟨d, 0, 0, 0⟩], [], [], [], [], [], [], [⟨d, 0, 0, 0⟩]],
    [], [], [], [], [], [], [[⟨d, 0, 0, 0⟩]]]
def slackQ (d : Int) (l : Zr) (neg : Bool) (bl : List Blk) : Q3 :=
  fr3 (ker neg bl) fun G => fr3 (rot G) fun G1 =>
    qa3 (pow7 d l) (qs3 (.negSucc 0) (qa3 G (qa3 G1 (rot G1))))

/-! ### Signs -/

/-- scale of the approximations of the powers of `β` -/
def p3 : Nat := pw 2400
where
  /-- power of three -/
  pw (n : Nat) : Nat := 3 ^ n
/-- lower approximations of `p3² √5`, `p3 β`, `p3 β²`, `p3 β³` -/
structure Ap where
  (s5 s1 s2 s3 : Nat)
def apOK (A : Ap) : Bool :=
  let q := p3 * p3
  (Nat.ble (A.s5 * A.s5) (5 * (q * q)) && Nat.ble (5 * (q * q)) ((A.s5 + 1) * (A.s5 + 1))) &&
  ((Nat.ble (A.s1 * A.s1) (75 * q + 30 * A.s5) &&
    Nat.ble (75 * q + 30 * (A.s5 + 1)) ((A.s1 + 1) * (A.s1 + 1))) &&
  ((Nat.ble (A.s2 * p3) (75 * q + 30 * A.s5) &&
    Nat.ble (75 * q + 30 * (A.s5 + 1)) ((A.s2 + 1) * p3)) &&
  (Nat.ble (A.s3 * A.s3) (1434375 * q + 641250 * A.s5) &&
    Nat.ble (1434375 * q + 641250 * (A.s5 + 1)) ((A.s3 + 1) * (A.s3 + 1)))))
/-- lower bound of `x s` for `s ≤ s' ≤ s + 1` -/
def lom (x : Int) (s : Nat) : Int := zmul x (cond (nonneg x) (.ofNat s) (.ofNat (Nat.succ s)))
/-- lower bound of `p3 x`, exact up to `|b| + |c| + |d|` -/
def zlo (A : Ap) (x : Zr) : Int :=
  zadd (zmul x.a (.ofNat p3)) (zadd (lom x.b A.s1) (zadd (lom x.c A.s2) (lom x.d A.s3)))
def znn (A : Ap) (x : Zr) : Bool := nonneg (zlo A x)
def blOK (A : Ap) (l : List Blk) : Bool := l.all fun b => b.sq.all fun q => znn A q.w

/-- comparison with rounded coefficients: `|3^50 x - d r| ≤ d` -/
def near (A : Ap) (d : Int) (x : Zr) (r : Int) : Bool :=
  zf (zrsc (.ofNat 717897987691852588770249) x) fun y =>
  znn A ⟨zadd y.a (zmul d (zadd (Int.neg r) 1)), y.b, y.c, y.d⟩ &&
  znn A ⟨zadd (Int.neg y.a) (zmul d (zadd r 1)), Int.neg y.b, Int.neg y.c, Int.neg y.d⟩
/-- entrywise comparison of lists of length at most `n` -/
def nearN (z : α) (w : β) (f : α → β → Bool) (n : Nat) : List α → List β → Bool :=
  Nat.rec (motive := fun _ => List α → List β → Bool) (fun p q => p.isEmpty && q.isEmpty)
    (fun _ ih p q => f (hd z p) (hd w q) && ih (tl p) (tl q)) n
def near3 (A : Ap) (n : Nat) (d : Int) : Q3 → P3 → Bool :=
  nearN [] [] (nearN [] [] (nearN z0 0 (near A d) n) n) n

/-! ### Formal derivatives -/

section deriv
variable (sb : α → List α → List α) (sk : Nat → α → α)
/-- `∑ (k + i) a_i t^i` -/
def derk (l : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun a _ ih k => sb (sk k a) (seqN (Nat.add k 1) fun k' => ih k')) l
def der (l : List α) : List α := derk sb sk (tl l) 1
/-- multiplication of a list by an integer -/
def sk1 (k : Nat) : List α → List α := smap sb (sk k)
def dD2 (p : List (List (List α))) : List (List (List α)) :=
  smap List.cons (smap List.cons (der sb sk)) p
def dD1 (p : List (List (List α))) : List (List (List α)) :=
  smap List.cons (der List.cons (sk1 sb sk)) p
def dD0 (p : List (List (List α))) : List (List (List α)) :=
  der List.cons (sk1 List.cons (sk1 sb sk)) p
end deriv

/-! ### Exact conditions at the contacts -/

/-- the Gram determinant `1 ± 2xyz - x² - y² - z²` -/
def Di (neg : Bool) : P3 := [[[1, 0, -1], [], [-1]], [[], [0, cond neg (-2) 2]], [[-1]]]
def qk (k : Nat) (x : Zr) : Zr := zrsc (.ofNat k) x
/-- `M^n p(C / M)` for a polynomial of degree at most `n` -/
def evN (C : Zr) (M n : Nat) : Q1 → Zr :=
  Nat.rec (motive := fun _ => Q1 → Zr) (fun p => hd z0 p)
    (fun n ih p => match p with
      | [] => z0
      | a :: p => zf (ih p) fun y =>
        zradd (zrsc (.ofNat (Nat.pow M (Nat.succ n))) a) (zrmul C y)) n
/-- the same for a polynomial with integer coefficients -/
def lft (p : P3) : Q3 := smap List.cons (smap List.cons (smap List.cons fun x => ⟨x, 0, 0, 0⟩)) p
def ev1 (C : Zr) (M : Nat) (p : Q2) : Q1 := smap zcons (evN C M 16) p
def ev2 (C : Zr) (M : Nat) (p : Q3) : Q2 := smap List.cons (ev1 C M) p
def fit (n : Nat) (p : List α) : Bool := Nat.ble p.length (Nat.succ n)
def fit3 (n : Nat) (p : List (List (List α))) : Bool :=
  fit n p && p.all fun q => fit n q && q.all fun r => fit n r

/-- contact `X / D`, multiplier `n0 + l0 x + l1 y + l2 z`, box `|M x - C| ≤ 1` -/
structure Ct where
  (X0 X1 X2 : Zr) (D0 D1 D2 : Nat) (n0 l0 l1 l2 C0 C1 C2 : Int) (M0 M1 M2 : Nat)

/-- values of the polynomial and of its three first-order derivatives at a contact, scaled -/
structure Val where
  (v g0 g1 g2 : Zr)
/-- `Z` and `Z'` are the values of the polynomial and of its `z`-derivative at `z = X2 / D2` -/
def valC (c : Ct) (Z Z' : Q2) (f : Val → Bool) : Bool :=
  fr1 (ev1 c.X1 c.D1 Z) fun Y => fr1 (ev1 c.X1 c.D1 Z') fun Y2 =>
  fr1 (ev1 c.X1 c.D1 (smap List.cons (der zcons qk) Z)) fun Y1 =>
  zf (evN c.X0 c.D0 16 Y) fun v => zf (evN c.X0 c.D0 16 (der zcons qk Y)) fun g0 =>
  zf (evN c.X0 c.D0 16 Y1) fun g1 => zf (evN c.X0 c.D0 16 Y2) fun g2 => f ⟨v, g0, g1, g2⟩
def valD (neg : Bool) (c : Ct) (f : Val → Bool) : Bool :=
  valC c (ev2 c.X2 c.D2 (lft (Di neg))) (ev2 c.X2 c.D2 (dD2 zcons qk (lft (Di neg)))) f
/-- the contact lies in the unit cube and in its box -/
def inOK (A : Ap) (X : Zr) (D : Nat) (C : Int) (M : Nat) : Bool :=
  (Nat.blt 0 D && (Nat.blt 0 M && pos C)) &&
  (znn A (zradd ⟨D, 0, 0, 0⟩ (zrsc (-1) X)) &&
  (znn A (zradd (zrsc M X) ⟨(1 - C) * D, 0, 0, 0⟩) &&
    znn A (zradd ⟨(C + 1) * D, 0, 0, 0⟩ (zrsc (-M) X))))
def ptOK (A : Ap) (c : Ct) : Bool :=
  inOK A c.X0 c.D0 c.C0 c.M0 && (inOK A c.X1 c.D1 c.C1 c.M1 && inOK A c.X2 c.D2 c.C2 c.M2)
/-- vanishing value and gradient -/
def inrOK (c : Ct) (Z Z' : Q2) : Bool :=
  valC c Z Z' fun s => isz s.v && (isz s.g0 && (isz s.g1 && isz s.g2))
/-- the gradient is the multiple `λ` of the gradient of the Gram determinant, and `n0` is the
rounded value of `λ - l·c`; `d` is the common denominator -/
def copOK (A : Ap) (d : Int) (neg : Bool) (c : Ct) (Z Z' : Q2) : Bool :=
  valC c Z Z' fun s => valD neg c fun g =>
  isz s.v && (isz g.v && (isz (zradd (zrmul s.g0 g.g2) (zrsc (-1) (zrmul s.g2 g.g0))) &&
  (isz (zradd (zrmul s.g1 g.g2) (zrsc (-1) (zrmul s.g2 g.g1))) &&
  (pos (zlo A (zrsc (-1) g.g2)) &&
  zf (zradd ⟨c.n0 * (c.D0 * (c.D1 * c.D2)), 0, 0, 0⟩ (zradd (zrsc (c.l0 * (c.D1 * c.D2)) c.X0)
    (zradd (zrsc (c.l1 * (c.D0 * c.D2)) c.X1) (zrsc (c.l2 * (c.D0 * c.D1)) c.X2)))) fun q =>
  zf (zradd (zrsc (717897987691852588770249 * (c.D0 * (c.D1 * c.D2))) s.g2)
    (zrsc (-d) (zrmul q g.g2))) fun t =>
  zf (zrsc (-(d * (c.D0 * (c.D1 * c.D2)))) g.g2) fun b =>
  znn A (zradd b t) && znn A (zradd b (zrsc (-1) t))))))
/-- the corner `(1, 1, 1)` -/
def corOK (c : Ct) (Z Z' : Q2) : Bool :=
  (isz (zradd ⟨c.D0, 0, 0, 0⟩ (zrsc (-1) c.X0)) && (isz (zradd ⟨c.D1, 0, 0, 0⟩ (zrsc (-1) c.X1)) &&
    isz (zradd ⟨c.D2, 0, 0, 0⟩ (zrsc (-1) c.X2)))) && valC c Z Z' fun s => isz s.v

/-- exact conditions for a contact of type `t` (`0`: interior, `1`: coplanar, else corner) -/
def conX (A : Ap) (d : Int) (neg : Bool) (t : Nat) (c : Ct) (Z Z' : Q2) : Bool :=
  ptOK A c && cond (Nat.beq t 0) (inrOK c Z Z')
    (cond (Nat.beq t 1) (copOK A (3 * d) neg c Z Z') (corOK c Z Z'))
/-- the contact with last coordinate `X / D` -/
def Ct.last (c : Ct) (X : Zr) (D : Nat) : Ct :=
  ⟨c.X0, c.X1, X, c.D0, c.D1, D, c.n0, c.l0, c.l1, c.l2, c.C0, c.C1, c.C2, c.M0, c.M1, c.M2⟩
/-- a group of contacts with common last coordinate -/
def grpOK (A : Ap) (d : Int) (l : Zr) (neg : Bool) (bl : List Blk) (X : Zr) (D : Nat)
    (cs : List (Nat × Ct)) : Bool :=
  fr3 (slackQ d l neg bl) fun S => fit3 16 S && fr2 (ev2 X D S) fun Z =>
    fr2 (ev2 X D (dD2 zcons qk S)) fun Z' => cs.all fun p => conX A d neg p.1 (p.2.last X D) Z Z'

end

end PFrameR3P7.Chk
