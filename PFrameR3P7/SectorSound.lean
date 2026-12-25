module

public import PFrameR3P7.SearchSound
public import PFrameR3P7.Certs.Hess1
public import PFrameR3P7.Certs.Hess2
public import PFrameR3P7.Certs.Hess3
public import PFrameR3P7.Certs.Hess4
public import PFrameR3P7.Certs.Hess5
public import PFrameR3P7.Certs.Hess6
public import PFrameR3P7.Certs.Hess7
public import PFrameR3P7.Certs.Hess8
public import PFrameR3P7.Certs.Hess9
public import PFrameR3P7.Certs.Exact1
public import PFrameR3P7.Certs.Exact2
public import PFrameR3P7.Certs.Exact3
public import PFrameR3P7.Certs.Exact4
public import PFrameR3P7.Certs.Exact5
public import PFrameR3P7.Certs.Exact6
public import PFrameR3P7.Certs.Exact7
public import PFrameR3P7.Certs.Exact8
public import PFrameR3P7.Certs.Exact9
public import PFrameR3P7.Certs.Exact10
public import PFrameR3P7.Certs.Exact11

/-!
# The two sectors satisfy the hypotheses of the search
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameR3P7.Chk

variable {α : Type}

theorem apx_ok : apOK apx = true := by decide +kernel
theorem den3_pos : (0 : ℤ) < 3 * den3 := by decide +kernel
theorem root_apx : Root apx bet := root_of_ok apx_ok

/-- the slack in one sector divided by its denominator -/
noncomputable def Slk (neg : Bool) (x y z : ℝ) : ℝ :=
  f3 bet x y z (slackQ den3 lcst neg blocks) / ((3 * den3 : ℤ) : ℝ)

theorem mem_chunk {l : List α} {i : ℕ} {b : α} (h : b ∈ l.drop i) :
    b ∈ (l.drop i).take 3 ∨ b ∈ l.drop (i + 3) := by
  rw [← List.take_append_drop 3 (l.drop i), List.mem_append, List.drop_drop] at h
  exact h

theorem sector_of {R Dp : P3} {bs : List Bx} {cs : List (ℕ × Ct)} (neg : Bool)
    (hn : near3 apx 17 (3 * den3) (slackQ den3 lcst neg blocks) R = true)
    (hf : fit3 16 (slackQ den3 lcst neg blocks) = true)
    (hc : ∀ p ∈ cs, Exct apx den3 neg (slackQ den3 lcst neg blocks) p)
    (hh : ∀ b ∈ bs, ∃ p ∈ cs, hesOK R neg p.1 p.2 b = true)
    (hD : ∀ x y z, e3 x y z Dp = 717897987691852588770249 * gd (sgn neg) x y z) :
    Sector (Slk neg) (gd (sgn neg)) 717897987691852588770249 R Dp 4913 bs where
  hH := by norm_num
  hD := hD
  hR := fun x y z hx hy hz =>
    (near3_sound root_apx den3_pos hn hx hy hz).trans_eq (by norm_num)
  hb := fun b hb X Y Z hB h1 h2 h3 h4 => by
    obtain ⟨p, hp, k⟩ := hh b hb
    have := contact_nonneg root_apx den3_pos rfl hn hf (hc p hp) k hB ((h1.trans h2).trans h3)
      (h2.trans h3) h3 (by rw [e3_Di]; exact h4)
    refine nonneg_of_mul_nonneg_right (a := 717897987691852588770249) ?_ (by norm_num)
    rw [Slk]
    refine this.trans_eq ?_
    ring

theorem near_of {A : Ap} {n : ℕ} {d : ℤ} {S : Q3} {R : P3}
    (h : (fr3 S fun S => near3 A n d S R) = true) : near3 A n d S R = true := by
  rwa [fr3_eq] at h
theorem nearp : near3 apx 17 (3 * den3) (slackQ den3 lcst false blocks) Rp = true :=
  near_of nrp
theorem nearm : near3 apx 17 (3 * den3) (slackQ den3 lcst true blocks) Rm = true :=
  near_of nrm

theorem exctp : ∀ p ∈ ctp, Exct apx den3 false (slackQ den3 lcst false blocks) p := by
  have h0 := (grp_sound exp_0 (by simp [ctp0, Ct.last])).2
  have h1 := (grp_sound exp_1 (by simp [ctp1, Ct.last])).2
  have h2 := (grp_sound exp_2 (by simp [ctp2, Ct.last])).2
  have h3 := (grp_sound exp_3 (by simp [ctp3, Ct.last])).2
  have h4 := (grp_sound exp_4 (by simp [ctp4, Ct.last])).2
  intro p hp
  simp only [ctp, List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp)
  · exact h0 p hp
  · exact h1 p hp
  · exact h2 p hp
  · exact h3 p hp
  · exact h4 p hp
theorem exctm : ∀ p ∈ ctm, Exct apx den3 true (slackQ den3 lcst true blocks) p := by
  have h0 := (grp_sound exm_0 (by simp [ctm0, Ct.last])).2
  have h1 := (grp_sound exm_1 (by simp [ctm1, Ct.last])).2
  have h2 := (grp_sound exm_2 (by simp [ctm2, Ct.last])).2
  have h3 := (grp_sound exm_3 (by simp [ctm3, Ct.last])).2
  intro p hp
  simp only [ctm, List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp)
  · exact h0 p hp
  · exact h1 p hp
  · exact h2 p hp
  · exact h3 p hp

theorem hes_chunk {R : P3} {neg : Bool} {l : List (ℕ × Ct)} {bs : List Bx} {i k : ℕ}
    (h : hesAll R neg ((l.drop i).take k) ((bs.drop i).take k) = true) :
    ∀ b ∈ (bs.drop i).take k, ∃ p ∈ l, hesOK R neg p.1 p.2 b = true := fun b hb => by
  obtain ⟨p, hp, e⟩ := hesAll_get _ _ h b hb
  exact ⟨p, List.mem_of_mem_drop (List.mem_of_mem_take hp), e⟩

theorem hessp : ∀ b ∈ Bp, ∃ p ∈ ctp, hesOK Rp false p.1 p.2 b = true := by
  intro b h0
  have h0 : b ∈ Bp.drop 0 := h0
  refine (mem_chunk (l := Bp) (i := 0) h0).elim (hes_chunk hsp_0 b) fun h3 => ?_
  refine (mem_chunk (l := Bp) (i := 3) h3).elim (hes_chunk hsp_3 b) fun h6 => ?_
  refine (mem_chunk (l := Bp) (i := 6) h6).elim (hes_chunk hsp_6 b) fun h9 => ?_
  refine (mem_chunk (l := Bp) (i := 9) h9).elim (hes_chunk hsp_9 b) fun h12 => ?_
  refine (mem_chunk (l := Bp) (i := 12) h12).elim (hes_chunk hsp_12 b) fun h15 => ?_
  have e : Bp.drop 15 = (Bp.drop 15).take 2 := rfl
  exact hes_chunk hsp_15 b (e ▸ h15)
theorem hessm : ∀ b ∈ Bm, ∃ p ∈ ctm, hesOK Rm true p.1 p.2 b = true := by
  intro b h0
  have h0 : b ∈ Bm.drop 0 := h0
  refine (mem_chunk (l := Bm) (i := 0) h0).elim (hes_chunk hsm_0 b) fun h3 => ?_
  refine (mem_chunk (l := Bm) (i := 3) h3).elim (hes_chunk hsm_3 b) fun h6 => ?_
  have e : Bm.drop 6 = (Bm.drop 6).take 1 := rfl
  exact hes_chunk hsm_6 b (e ▸ h6)

theorem secp : Sector (Slk false) (gd (sgn false)) 717897987691852588770249 Rp Dp 4913 Bp :=
  sector_of false nearp (grp_sound exp_0 (by simp [ctp0, Ct.last])).1 exctp hessp fun x y z => by
    simp [Dp, e3, e2, e1, lev, gd, sgn]; ring
theorem secm : Sector (Slk true) (gd (sgn true)) 717897987691852588770249 Rm Dm 4913 Bm :=
  sector_of true nearm (grp_sound exm_0 (by simp [ctm0, Ct.last])).1 exctm hessm fun x y z => by
    simp [Dm, e3, e2, e1, lev, gd, sgn]; ring

end PFrameR3P7.Chk
