module

public import PFrameR3P7.CheckerSound
public import PFrameR3P7.SlackExact

/-!
# Soundness of the exact slack polynomial over `ℤ[β]`
-/

@[expose] public section

namespace PFrameR3P7.Chk

variable {α β : Type}

theorem pow_cast_pos (n : ℕ) : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) :=
  Nat.cast_pos.2 (Nat.pow_pos (by norm_num))
theorem p3_eq : ∃ n, p3 = p3.pw n := ⟨2400, rfl⟩
theorem p3_pos : (0 : ℝ) < p3 := by
  obtain ⟨n, hn⟩ := p3_eq
  rw [hn]; exact pow_cast_pos n

/-- `θ = β` together with integer approximations of its powers -/
structure Root (A : Ap) (θ : ℝ) : Prop where
  sq : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125
  lo1 : (A.s1 : ℝ) ≤ p3 * θ
  hi1 : (p3 : ℝ) * θ ≤ A.s1 + 1
  lo2 : (A.s2 : ℝ) ≤ p3 * (θ * θ)
  hi2 : (p3 : ℝ) * (θ * θ) ≤ A.s2 + 1
  lo3 : (A.s3 : ℝ) ≤ p3 * (θ * (θ * θ))
  hi3 : (p3 : ℝ) * (θ * (θ * θ)) ≤ A.s3 + 1

/-- the generator `β = √(75 + 30 √5)` of the number field -/
noncomputable def bet : ℝ := √(75 + 30 * √5)

theorem bet_sq : bet * bet = 75 + 30 * √5 := Real.mul_self_sqrt (by positivity)
theorem sqrt5_sq : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
theorem bet_quart : bet * bet * (bet * bet) = 150 * (bet * bet) - 1125 := by
  rw [bet_sq]; linear_combination 900 * sqrt5_sq

theorem le_of_sq {a b c d : ℝ} (hb : 0 ≤ b) (h : a * a ≤ c) (e : c ≤ d) (k : d = b * b) :
    a ≤ b := by
  rcases le_total a 0 with ha | ha
  · exact ha.trans hb
  · exact (mul_self_le_mul_self_iff ha hb).2 (h.trans (e.trans k.le))

theorem root_of_ok {A : Ap} (h : apOK A = true) : Root A bet := by
  simp only [apOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := h
  have cst := fun {a b : ℕ} (h : a ≤ b) => (Nat.cast_le (α := ℝ)).2 h
  have a1 := cst a1
  have a2 := cst a2
  have b1 := cst b1
  have b2 := cst b2
  have c1 := cst c1
  have c2 := cst c2
  have d1 := cst d1
  have d2 := cst d2
  push_cast at a1 a2 b1 b2 c1 c2 d1 d2
  have hp := p3_pos
  have h0 : 0 ≤ bet := Real.sqrt_nonneg _
  have h5 := sqrt5_sq
  have hb := bet_sq
  set p : ℝ := (p3 : ℝ)
  have e5 : 5 * (p * p * (p * p)) = (p * p * √5) * (p * p * √5) := by
    linear_combination -(p * p * (p * p)) * h5
  have l5 : (A.s5 : ℝ) ≤ p * p * √5 := le_of_sq (by positivity) a1 le_rfl e5
  have u5 : p * p * √5 ≤ A.s5 + 1 := le_of_sq (by positivity) (e5.symm.le.trans a2) le_rfl rfl
  have e2 : p * bet * (p * bet) = 75 * (p * p) + 30 * (p * p * √5) := by
    linear_combination p * p * hb
  have e3 : p * (bet * (bet * bet)) * (p * (bet * (bet * bet)))
      = 1434375 * (p * p) + 641250 * (p * p * √5) := by
    have : bet * (bet * bet) * (bet * (bet * bet)) = 1434375 + 641250 * √5 := by
      linear_combination (bet * bet) * bet_quart + 150 * bet_quart + 21375 * hb
    linear_combination p * p * this
  refine ⟨bet_quart, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_sq (by positivity) b1 (by linarith) e2.symm
  · exact le_of_sq (by positivity) (e2.le.trans (by linarith)) b2 rfl
  · refine le_of_mul_le_mul_right ?_ hp; linarith
  · refine le_of_mul_le_mul_right ?_ hp; linarith
  · exact le_of_sq (by positivity) d1 (by linarith) e3.symm
  · exact le_of_sq (by positivity) (e3.le.trans (by linarith)) d2 rfl

/-- real value of `a + b β + c β² + d β³` -/
def ez (θ : ℝ) (x : Zr) : ℝ := x.a + x.b * θ + x.c * (θ * θ) + x.d * (θ * (θ * θ))
/-- evaluation of polynomials over `ℤ[β]` -/
def f1 (θ z : ℝ) : Q1 → ℝ := lev (ez θ) z
def f2 (θ y z : ℝ) : Q2 → ℝ := lev (f1 θ z) y
def f3 (θ x y z : ℝ) : Q3 → ℝ := lev (f2 θ y z) x

variable {θ x y z a b t : ℝ} {A : Ap}

theorem zf_eq (x : Zr) (f : Zr → α) : zf x f = f x := by
  cases x; simp only [zf, seqI_eq]
theorem ez_z0 : ez θ z0 = 0 := by simp [ez, z0]
theorem zcons_eq (x : Zr) (l : Q1) : zcons x l = x :: l := zf_eq _ _
theorem ez_add (x y : Zr) : ez θ (zradd x y) = ez θ x + ez θ y := by
  simp only [ez, zradd, zadd_cast]; ring
theorem ez_mul (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (x y : Zr) :
    ez θ (zrmul x y) = ez θ x * ez θ y := by
  simp only [ez, zrmul, seqI_eq, zadd_cast, zmul_cast]
  push_cast
  linear_combination -((x.b * y.d + x.c * y.c + x.d * y.b : ℝ) + (x.c * y.d + x.d * y.c) * θ
    + x.d * y.d * (θ * θ) + 150 * (x.d * y.d)) * h
theorem ez_sc (c : ℤ) (x : Zr) : ez θ (zrsc c x) = c * ez θ x := by
  simp only [ez, zrsc, zmul_cast]; ring
theorem ez_int (c : ℤ) : ez θ ⟨c, 0, 0, 0⟩ = c := by simp [ez]
theorem iz0_iff {x : ℤ} : iz0 x = true ↔ x = 0 := by
  rcases x with (_ | n) | n
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd (Int.ofNat.inj h) (Nat.succ_ne_zero n)⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h (Int.negSucc_ne_zero n)⟩
theorem isq_ez {C : Zr} (h : isq C = true) : ez θ C = C.a := by
  simp only [isq, Bool.and_eq_true, iz0_iff] at h
  simp [ez, h.1, h.2.1, h.2.2]
theorem isz_ez {C : Zr} (h : isz C = true) : ez θ C = 0 := by
  simp only [isz, Bool.and_eq_true] at h
  rw [isq_ez h.2, iz0_iff.1 h.1, Int.cast_zero]

theorem f1_add (p q : Q1) : f1 θ z (qa1 p q) = f1 θ z p + f1 θ z q := lev_ladd zcons_eq ez_add p q
theorem f2_add (p q : Q2) : f2 θ y z (qa2 p q) = f2 θ y z p + f2 θ y z q :=
  lev_ladd cons_eq f1_add p q
theorem f3_add (p q : Q3) : f3 θ x y z (qa3 p q) = f3 θ x y z p + f3 θ x y z q :=
  lev_ladd cons_eq f2_add p q
theorem f1_sc (c : ℤ) (p : Q1) : f1 θ z (qs1 c p) = c * f1 θ z p := lev_smap zcons_eq (ez_sc c) p
theorem f2_sc (c : ℤ) (p : Q2) : f2 θ y z (qs2 c p) = c * f2 θ y z p := lev_smap cons_eq (f1_sc c) p
theorem f3_sc (c : ℤ) (p : Q3) : f3 θ x y z (qs3 c p) = c * f3 θ x y z p :=
  lev_smap cons_eq (f2_sc c) p
theorem f1_mul (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (c : Zr) (p : Q1) :
    f1 θ z (qm1 c p) = ez θ c * f1 θ z p := by
  unfold qm1
  rcases hc : isq c with _ | _
  · exact lev_smap zcons_eq (ez_mul h c) p
  · rw [isq_ez hc]
    rcases h0 : iz0 c.a with _ | _
    · exact f1_sc c.a p
    · rw [iz0_iff.1 h0]; simp [f1, lev]

theorem fr1_eq (p : Q1) (k : Q1 → β) : fr1 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fr1 (a :: p) k = fr1 p fun l => zf a fun y => k (y :: l) := rfl
    rw [this, ih, zf_eq]
theorem fr2_eq (p : Q2) (k : Q2 → β) : fr2 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fr2 (a :: p) k = fr2 p fun l => fr1 a fun a' => k (a' :: l) := rfl
    rw [this, ih, fr1_eq]
theorem fr3_eq (p : Q3) (k : Q3 → β) : fr3 p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    have : fr3 (a :: p) k = fr3 p fun l => fr2 a fun a' => k (a' :: l) := rfl
    rw [this, ih, fr2_eq]

/-! ### The kernel -/

/-- value of `∑ u_i p_i` -/
def qv (θ z : ℝ) : List ℤ → List Q1 → ℝ
  | u :: us, p :: ps => u * f1 θ z p + qv θ z us ps
  | _, _ => 0
/-- value of `∑ r_i p_i` -/
def rv (θ z : ℝ) : Q1 → List Q1 → ℝ
  | u :: us, p :: ps => ez θ u * f1 θ z p + rv θ z us ps
  | _, _ => 0
/-- value of `∑ B_ij p_i(a) p_j(b)` -/
def mv (θ a b : ℝ) (P : List Q1) : Q2 → List Q1 → ℝ
  | r :: B, p :: ps => f1 θ a p * rv θ b r P + mv θ a b P B ps
  | _, _ => 0
/-- value of a sum of weighted squares -/
def sqV (θ a b : ℝ) (P : List Q1) (l : List Sq) : ℝ :=
  (l.map fun s => ez θ s.w * (qv θ a s.u P * qv θ b s.u P)).sum
/-- value of a list of monomials -/
def tmV (a b t : ℝ) (l : List Tm) : ℝ :=
  (l.map fun m => (m.c : ℝ) * (a ^ m.i * b ^ m.j * t ^ m.l)).sum
/-- value of the kernel -/
def kerV (θ a b t : ℝ) (l : List Blk) : ℝ :=
  (l.map fun k => a ^ k.e * b ^ k.e * (tmV a b t k.tm * sqV θ a b k.P k.sq)).sum
/-- sign of a sector -/
def sgn (neg : Bool) : ℝ := bif neg then -1 else 1

theorem rv_nil (P : List Q1) : rv θ z [] P = 0 := by simp [rv]
theorem rv_add (r r' : Q1) (P : List Q1) : rv θ z (qa1 r r') P = rv θ z r P + rv θ z r' P := by
  induction r generalizing r' P with
  | nil => rw [rv_nil, zero_add]; rfl
  | cons x r ih =>
    cases r' with
    | nil => rw [rv_nil, add_zero]; rfl
    | cons y r' =>
      have : qa1 (x :: r) (y :: r') = zcons (zradd x y) (qa1 r r') := rfl
      rw [this, zcons_eq]
      cases P with
      | nil => simp [rv]
      | cons p P => simp only [rv, ih, ez_add]; ring
theorem mv_add (P : List Q1) (B B' : Q2) (ps : List Q1) :
    mv θ a b P (qa2 B B') ps = mv θ a b P B ps + mv θ a b P B' ps := by
  induction B generalizing B' ps with
  | nil =>
    have : mv θ a b P [] ps = 0 := by simp [mv]
    rw [this, zero_add]; rfl
  | cons r B ih =>
    cases B' with
    | nil =>
      have : mv θ a b P [] ps = 0 := by simp [mv]
      rw [this, add_zero]; rfl
    | cons r' B' =>
      have : qa2 (r :: B) (r' :: B') = qa1 r r' :: qa2 B B' := rfl
      rw [this]
      cases ps with
      | nil => simp [mv]
      | cons p ps => simp only [mv, ih, rv_add]; ring

theorem mv_outer (s : Sq) (P : List Q1) :
    mv θ a b P (outer s) P = ez θ s.w * (qv θ a s.u P * qv θ b s.u P) := by
  have h1 : ∀ (x : ℤ) (u : List ℤ) (P : List Q1),
      rv θ b (smap zcons (fun y => zrsc (zmul x y) s.w) u) P = ez θ s.w * x * qv θ b u P := by
    intro x u
    induction u with
    | nil => intro P; simp [smap_nil, rv, qv]
    | cons y u ih =>
      intro P
      rw [smap_cons, zcons_eq]
      cases P with
      | nil => simp [rv, qv]
      | cons p P => simp only [rv, qv, ih, ez_sc, zmul_cast]; ring
  have h2 : ∀ (u : List ℤ) (ps : List Q1), mv θ a b P (smap List.cons (fun x => cond (iz0 x) []
      (smap zcons (fun y => zrsc (zmul x y) s.w) s.u)) u) ps
      = ez θ s.w * qv θ a u ps * qv θ b s.u P := by
    intro u
    induction u with
    | nil => intro ps; simp [smap_nil, mv, qv]
    | cons x u ih =>
      intro ps
      rw [smap_cons]
      cases ps with
      | nil => simp [mv, qv]
      | cons p ps =>
        have h3 : rv θ b (cond (iz0 x) [] (smap zcons (fun y => zrsc (zmul x y) s.w) s.u)) P
            = ez θ s.w * x * qv θ b s.u P := by
          rcases h : iz0 x with _ | _
          · exact h1 x s.u P
          · rw [iz0_iff.1 h]; simp [rv]
        simp only [mv, qv, ih, h3]; ring
  exact (h2 s.u P).trans (by ring)

theorem mv_gram (l : List Sq) (P : List Q1) : mv θ a b P (gram l) P = sqV θ a b P l := by
  induction l with
  | nil => simp [gram, mv, sqV]
  | cons s l ih =>
    have : gram (s :: l) = qa2 (outer s) (gram l) := rfl
    rw [this, mv_add, mv_outer, ih]
    simp only [sqV, List.map_cons, List.sum_cons]

theorem f1_comb (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (r : Q1) (P : List Q1) :
    f1 θ z (comb r P) = rv θ z r P := by
  induction r generalizing P with
  | nil => simp [comb, rv, f1, lev]
  | cons x r ih =>
    cases P with
    | nil => simp [comb, rv, f1, lev]
    | cons p P =>
      have : comb (x :: r) (p :: P) = qa1 (qm1 x p) (comb r P) := rfl
      rw [this, f1_add, f1_mul h, ih]; rfl

theorem f2_outs (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (P : List Q1) (B : Q2)
    (ps : List Q1) :
    f2 θ a b (outs ps (smap List.cons (fun r => comb r P) B)) = mv θ a b P B ps := by
  induction B generalizing ps with
  | nil => cases ps <;> simp [outs, smap_nil, mv, f2, lev]
  | cons r B ih =>
    cases ps with
    | nil => simp [outs, mv, f2, lev]
    | cons p ps =>
      have : outs (p :: ps) (smap List.cons (fun r => comb r P) (r :: B))
          = qa2 (smap List.cons (fun x => qm1 x (comb r P)) p)
            (outs ps (smap List.cons (fun r => comb r P) B)) := rfl
      have e : f2 θ a b (smap List.cons (fun x => qm1 x (comb r P)) p)
          = f1 θ b (comb r P) * f1 θ a p :=
        lev_smap (e := ez θ) (e' := f1 θ b) cons_eq (fun x => by rw [f1_mul h]; ring) p
      rw [this, f2_add, ih, e, f1_comb h]
      simp only [mv]; ring

theorem f2_gram (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (P : List Q1) (l : List Sq) :
    f2 θ a b (gramP P l) = sqV θ a b P l := by
  simp only [gramP, fr2_eq]
  rw [f2_outs h, mv_gram]

theorem lev_pad {e : α → ℝ} {z : α} (hz : e z = 0) (n : ℕ) (l : List α) :
    lev e t (pad z n l) = t ^ n * lev e t l := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    have : lev e t (pad z (n + 1) l) = e z + t * lev e t (pad z n l) := rfl
    rw [this, ih, hz]; ring

theorem sgc_cast (neg : Bool) (l : ℕ) (c : ℤ) :
    ((sgc neg l c : ℤ) : ℝ) * t ^ l = c * (sgn neg * t) ^ l := by
  cases neg with
  | false => simp [sgc, sgn]
  | true =>
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · have e : Even l := Nat.even_iff.2 h
      have hb : Nat.beq (Nat.mod l 2) 1 = false := by
        have : Nat.mod l 2 = 0 := h
        rw [this]; rfl
      have h' : sgc true l c = c := by simp only [sgc, hb]; rfl
      rw [h', mul_pow]; simp [sgn, e.neg_one_pow]
    · have e : Odd l := Nat.odd_iff.2 h
      have hb : Nat.beq (Nat.mod l 2) 1 = true := by
        have : Nat.mod l 2 = 1 := h
        rw [this]; rfl
      have h' : sgc true l c = -c := by
        have : sgc true l c = zmul (.negSucc 0) c := by simp only [sgc, hb]; rfl
        rw [this, zmul_eq]; simp
      rw [h', mul_pow]; simp [sgn, e.neg_one_pow]

theorem f3_tmQ (neg : Bool) (e : ℕ) (M : Q2) (m : Tm) : f3 θ t a b (tmQ neg e M m) =
    a ^ e * b ^ e * ((m.c * (a ^ m.i * b ^ m.j * (sgn neg * t) ^ m.l)) * f2 θ a b M) := by
  have h1 : f2 θ a b (smap List.cons
      (fun r => pad z0 (m.j + e) (qs1 (sgc neg m.l m.c) r)) M)
      = (b ^ (m.j + e) * (sgc neg m.l m.c : ℤ)) * f2 θ a b M :=
    lev_smap (e := f1 θ b) (e' := f1 θ b) cons_eq (fun r => by
      have := lev_pad (t := b) (e := ez θ) ez_z0 (m.j + e) (qs1 (sgc neg m.l m.c) r)
      rw [f1, this, ← f1, f1_sc]; ring) M
  unfold tmQ f3
  rw [lev_pad (e := f2 θ a b) (z := []) rfl]
  simp only [lev]
  have h2 := lev_pad (t := a) (e := f1 θ b) (z := []) rfl (m.i + e) (smap List.cons
      (fun r => pad z0 (m.j + e) (qs1 (sgc neg m.l m.c) r)) M)
  have h2' := h2.trans (congrArg (a ^ (m.i + e) * ·) h1)
  simp only [f2] at h2' ⊢
  rw [h2', pow_add, pow_add]
  linear_combination (a ^ m.i * a ^ e * (b ^ m.j * b ^ e) * lev (f1 θ b) a M) *
    sgc_cast (t := t) neg m.l m.c

theorem f3_tmsQ (neg : Bool) (e : ℕ) (M : Q2) (l : List Tm) : f3 θ t a b (tmsQ neg e M l) =
    a ^ e * b ^ e * (tmV a b (sgn neg * t) l * f2 θ a b M) := by
  induction l with
  | nil => simp [tmsQ, tmV, f3, lev]
  | cons m l ih =>
    have : f3 θ t a b (tmsQ neg e M (m :: l))
        = f3 θ t a b (tmQ neg e M m) + f3 θ t a b (tmsQ neg e M l) := f3_add _ _
    rw [this, ih, f3_tmQ]
    simp only [tmV, List.map_cons, List.sum_cons]
    ring

theorem f3_ker (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (neg : Bool) (l : List Blk) :
    f3 θ t a b (ker neg l) = kerV θ a b (sgn neg * t) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have : ker neg (k :: l)
        = fr2 (gramP k.P k.sq) fun M => qa3 (tmsQ neg k.e M k.tm) (ker neg l) := rfl
    rw [this, fr2_eq, f3_add, ih, f3_tmsQ, f2_gram h]
    simp only [kerV, List.map_cons, List.sum_cons]

/-! ### Rotation -/

theorem lev_mrg {e : α → ℝ} {z : α} (hz : e z = 0) (p : List α) (q : List (List α)) :
    lev (lev e x) t (mrg z p q) = lev e t p + x * lev (lev e x) t q := by
  induction p generalizing q with
  | nil =>
    have := lev_smap (sb := List.cons) (e := lev e x) (e' := lev e x) (t := t) (c := x)
      (f := fun r => z :: r) cons_eq (fun r => by simp [lev, hz]) q
    have h0 : lev e t ([] : List α) = 0 := rfl
    rw [h0, zero_add]
    exact this
  | cons a p ih =>
    cases q with
    | nil =>
      have : mrg z (a :: p) [] = [a] :: mrg z p [] := rfl
      rw [this]; simp only [lev, ih]; ring
    | cons r q =>
      have : mrg z (a :: p) (r :: q) = (a :: r) :: mrg z p q := rfl
      rw [this]; simp only [lev, ih]; ring

theorem f3_mrg2 (p : Q2) (q : Q3) : f3 θ y z x (mrg2 p q) = f2 θ y z p + x * f3 θ y z x q := by
  have h0 := fun (u : Q1) (v : Q2) => lev_mrg (x := x) (t := z) (e := ez θ) ez_z0 u v
  induction p generalizing q with
  | nil =>
    have := lev_smap (sb := List.cons) (e := f2 θ z x) (e' := f2 θ z x) (t := y) (c := x)
      (f := mrg z0 []) cons_eq (fun r => by
        have := h0 [] r
        simp only [lev, zero_add] at this
        exact this) q
    have h : f2 θ y z [] = 0 := rfl
    rw [h, zero_add]
    exact this
  | cons a p ih =>
    cases q with
    | nil =>
      have h1 : f3 θ y z x (mrg2 (a :: p) [])
        = f2 θ z x (mrg z0 a []) + y * f3 θ y z x (mrg2 p []) := rfl
      have h4 : f3 θ y z x [] = 0 := rfl
      have h2 : f2 θ z x (mrg z0 a []) = f1 θ z a + x * 0 := h0 a []
      have h3 : f2 θ y z (a :: p) = f1 θ z a + y * f2 θ y z p := rfl
      rw [h1, h2, ih, h3, h4]; ring
    | cons r q =>
      have h1 : f3 θ y z x (mrg2 (a :: p) (r :: q))
        = f2 θ z x (mrg z0 a r) + y * f3 θ y z x (mrg2 p q) := rfl
      have h2 : f2 θ z x (mrg z0 a r) = f1 θ z a + x * f2 θ z x r := h0 a r
      have h3 : f2 θ y z (a :: p) = f1 θ z a + y * f2 θ y z p := rfl
      have h4 : f3 θ y z x (r :: q) = f2 θ z x r + y * f3 θ y z x q := rfl
      rw [h1, h2, ih, h3, h4]; ring

theorem f3_rot (p : Q3) : f3 θ y z x (rot p) = f3 θ x y z p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have h1 : f3 θ y z x (rot (a :: p)) = f3 θ y z x (mrg2 a (rot p)) := rfl
    have h2 : f3 θ x y z (a :: p) = f2 θ y z a + x * f3 θ x y z p := rfl
    rw [h1, f3_mrg2, ih, h2]

/-- the slack in one sector, multiplied by the common denominator -/
def slackV (θ : ℝ) (d : ℤ) (l : Zr) (neg : Bool) (bl : List Blk) (x y z : ℝ) : ℝ :=
  d * (x ^ 7 + y ^ 7 + z ^ 7) + ez θ l - (kerV θ y z (sgn neg * x) bl + kerV θ x y (sgn neg * z) bl
    + kerV θ z x (sgn neg * y) bl)

theorem f3_slack (h : θ * θ * (θ * θ) = 150 * (θ * θ) - 1125) (d : ℤ) (l : Zr) (neg : Bool)
    (bl : List Blk) : f3 θ x y z (slackQ d l neg bl) = slackV θ d l neg bl x y z := by
  simp only [slackQ, fr3_eq, f3_add, f3_sc, f3_rot, f3_ker h, slackV]
  have : f3 θ x y z (pow7 d l) = d * (x ^ 7 + y ^ 7 + z ^ 7) + ez θ l := by
    simp only [f3, f2, f1, lev, pow7, ez_z0, ez_int]
    ring
  rw [this]; push_cast; ring

/-! ### Signs and rounding -/

/-- the error of `zlo` -/
def zer (x : Zr) : ℕ := x.b.natAbs + (x.c.natAbs + x.d.natAbs)

theorem lom_bounds {s : ℕ} {v : ℝ} (h1 : (s : ℝ) ≤ v) (h2 : v ≤ s + 1) (x : ℤ) :
    (lom x s : ℝ) ≤ x * v ∧ x * v ≤ lom x s + x.natAbs := by
  have hb : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hb]
  unfold lom
  rcases hn : nonneg x with _ | _
  · have hx : (x : ℝ) < 0 := by
      have : ¬ 0 ≤ x := fun k => by rw [nonneg_iff.2 k] at hn; cases hn
      exact_mod_cast not_le.1 this
    simp only [Bool.cond_false, zmul_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast
    rw [abs_of_neg hx]
    constructor <;> nlinarith
  · have hx : (0 : ℝ) ≤ x := by exact_mod_cast nonneg_iff.1 hn
    simp only [Bool.cond_true, zmul_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [abs_of_nonneg hx]
    constructor <;> nlinarith

theorem zlo_bounds (h : Root A θ) (x : Zr) :
    (zlo A x : ℝ) ≤ p3 * ez θ x ∧ p3 * ez θ x ≤ zlo A x + zer x := by
  have a := lom_bounds h.lo1 h.hi1 x.b
  have b := lom_bounds h.lo2 h.hi2 x.c
  have c := lom_bounds h.lo3 h.hi3 x.d
  simp only [zlo, zadd_cast, zmul_cast, Int.ofNat_eq_natCast, Int.cast_natCast, zer, ez]
  push_cast
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem znn_sound (h : Root A θ) {x : Zr} (hx : znn A x = true) : 0 ≤ ez θ x := by
  have h1 : (0 : ℝ) ≤ zlo A x := by exact_mod_cast nonneg_iff.1 hx
  exact nonneg_of_mul_nonneg_right (h1.trans (zlo_bounds h x).1) p3_pos
theorem zpos_sound (h : Root A θ) {x : Zr} (hx : pos (zlo A x) = true) : 0 < ez θ x := by
  have h1 : (0 : ℝ) < zlo A x := by exact_mod_cast pos_iff.1 hx
  exact pos_of_mul_pos_right (h1.trans_le (zlo_bounds h x).1) p3_pos.le

theorem near_sound (h : Root A θ) {d : ℤ} {x : Zr} {n : ℤ} (hx : near A d x n = true) :
    |717897987691852588770249 * ez θ x - d * n| ≤ d := by
  simp only [near, zf_eq, Bool.and_eq_true] at hx
  have h1 := znn_sound h hx.1
  have h2 := znn_sound h hx.2
  have hn : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
  simp only [ez, zrsc, zadd_cast, zmul_cast, hn, Int.ofNat_eq_natCast] at h1 h2 ⊢
  push_cast [zmul_cast] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem nearN_sound {e : α → ℝ} {e' : β → ℝ} {za : α} {wb : β} {f : α → β → Bool} {c d B : ℝ}
    (hz : e za = 0) (hw : e' wb = 0) (hf : ∀ a b, f a b = true → |c * e a - d * e' b| ≤ B)
    (ht : |t| ≤ 1) (n : ℕ) :
    ∀ p q, nearN za wb f n p q = true → |c * lev e t p - d * lev e' t q| ≤ n * B := by
  induction n with
  | zero =>
    intro p q h
    have h' : (p.isEmpty && q.isEmpty) = true := h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
    simp [h'.1, h'.2, lev]
  | succ n ih =>
    intro p q h
    have h' : (f (hd za p) (hd wb q) && nearN za wb f n (tl p) (tl q)) = true := h
    simp only [Bool.and_eq_true] at h'
    have := step_close ht (hf _ _ h'.1) (ih _ _ h'.2)
    rw [lev_split hz, lev_split hw]
    push_cast
    calc _ = |(c * e (hd za p) + t * (c * lev e t (tl p)))
          - (d * e' (hd wb q) + t * (d * lev e' t (tl q)))| := by ring_nf
      _ ≤ _ := this.trans (by linarith)

theorem near3_sound (h : Root A θ) {n : ℕ} {d : ℤ} (hd : 0 < d) {p : Q3} {q : P3}
    (H : near3 A n d p q = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |717897987691852588770249 * (f3 θ x y z p / d) - e3 x y z q| ≤ ((n * (n * n) : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := nearN_sound (e := ez θ) (e' := fun a : ℤ => (a : ℝ)) (f := near A d) ez_z0
    Int.cast_zero (fun a b hab => near_sound h hab) hz n
  have h2 := nearN_sound (e := f1 θ z) (e' := e1 z) (za := []) (wb := []) rfl rfl h1 hy n
  have h3 := nearN_sound (e := f2 θ y z) (e' := e2 y z) (za := []) (wb := []) rfl rfl h2 hx n _ _ H
  have e : 717897987691852588770249 * (f3 θ x y z p / d) - e3 x y z q
      = (717897987691852588770249 * lev (f2 θ y z) x p - d * lev (e2 y z) x q) / d := by
    unfold f3 e3; field_simp
  rw [e, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  push_cast
  linarith

end PFrameR3P7.Chk
