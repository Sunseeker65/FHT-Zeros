import FHTZeros.SevenValue
import FHTZeros.SevenDNumber
import FHTZeros.SevenDProgram

/-!
# The functions of the chain for D₇

`near9_is`, `near9c_is`, `nine_is`: every object that the programs `near9`, `near9c` and `nine` build stands
for its function.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ}

/-! ### The functions near the bang -/

noncomputable def wn (n t : ℝ) : ℝ := FHTZeros.gg n t * (FHTZeros.gg n t * FHTZeros.del n t)
noncomputable def wnv (n t : ℝ) : ℝ := ggv n t * (FHTZeros.gg n t * FHTZeros.del n t) + FHTZeros.gg n t * gdv n t
noncomputable def an (n t : ℝ) : ℝ := FHTZeros.gg n t * FHTNum.mid n t
noncomputable def anv (n t : ℝ) : ℝ := ggv n t * FHTNum.mid n t + FHTZeros.gg n t * midv n t
noncomputable def Tn (n t : ℝ) : ℝ := -dFive n - nuu n t
noncomputable def Tnv (n t : ℝ) : ℝ := dJ n - nuuv n t
noncomputable def lg5v (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * cThreev n y
noncomputable def Qn (n t : ℝ) : ℝ := 8 * (FHTZeros.gg n t * lgg n t) + mTwo n t
noncomputable def Qnv (n t : ℝ) : ℝ := 8 * (ggv n t * lgg n t + FHTZeros.gg n t * lggv n t) + mTwov n t
noncomputable def nu9 (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * cFv n y
/-- The number that stands with cos 0 in D₇. -/
noncomputable def dG (n : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), ex y * cFv n y

theorem lgv_form (n t : ℝ) : lgv n t = ex t * lg5v n t := rfl
theorem tsv_form (n t : ℝ) : tsv n t = up t * (dG n - nu9 n t) := rfl
theorem lagg_form (n t : ℝ) : lagg n t = ex t * lgg n t := rfl
theorem up_ne (t : ℝ) : FHTZeros.up t ≠ 0 := fun z => by
  have := ex_up t
  rw [z] at this
  simp at this
theorem ex_inv (t : ℝ) : ex t = (FHTZeros.up t)⁻¹ := eq_inv_of_mul_eq_one_left (ex_up t)

section
variable (h0 : 0 < n) (h1 : n < 1)
include h0 h1

theorem hB_near (t : ℝ) : hB n t = FHTZeros.up t * (((-8 : ℤ) : ℝ) * (an n t + (intB n - FHTZeros.lam n t)) +
    ((4 : ℤ) : ℝ) * wn n t) := by
  have u := up_ne t
  unfold hB an wn
  rw [lead_form h0 h1, av_form, Bg_form, ex_inv]
  push_cast
  field_simp
  ring
omit h0 h1 in
theorem hBv_near (t : ℝ) : hBv n t = FHTZeros.up t * (((-8 : ℤ) : ℝ) * (anv n t + hhv n t) +
    ((4 : ℤ) : ℝ) * wnv n t) := by
  have u := up_ne t
  unfold hBv anv wnv gdv
  rw [leadv_form, av_form, Bg_form, avv_form, Bgv_form, ex_inv]
  push_cast
  field_simp
  ring

theorem fB_near (t : ℝ) : fB n t = ((16 : ℤ) : ℝ) * ((intB n - FHTZeros.lam n t) * (lgg n t + ((-1 : ℤ) : ℝ) *
      (FHTZeros.del n t * (FHTZeros.gg n t * FHTZeros.del n t)))) +
    ((8 : ℤ) : ℝ) * (FHTZeros.gg n t * FHTZeros.del n t * (FHTZeros.gg n t * FHTZeros.del n t *
      (FHTZeros.gg n t * FHTZeros.del n t) + ((-2 : ℤ) : ℝ) * (FHTZeros.gg n t * lgg n t))) +
    ((-2 : ℤ) : ℝ) * (FHTZeros.gg n t * B7.lg5 n t + FHTZeros.del n t * Tn n t) := by
  have u := up_ne t
  unfold fB Tn
  rw [lead_form h0 h1, av_form, Bg_form, lagg_form, tl_form, B7.lg_form, ex_inv]
  push_cast
  field_simp
  ring

theorem fBv_near (t : ℝ) : fBv n t = ((16 : ℤ) : ℝ) * (hhv n t * (lgg n t + ((-1 : ℤ) : ℝ) *
      (FHTZeros.del n t * (FHTZeros.gg n t * FHTZeros.del n t))) + (intB n - FHTZeros.lam n t) *
      (lggv n t + ((-1 : ℤ) : ℝ) * (delv n t * (FHTZeros.gg n t * FHTZeros.del n t) + FHTZeros.del n t * gdv n t))) +
    ((8 : ℤ) : ℝ) * (gdv n t * (FHTZeros.gg n t * FHTZeros.del n t * (FHTZeros.gg n t * FHTZeros.del n t) +
      ((-2 : ℤ) : ℝ) * (FHTZeros.gg n t * lgg n t)) + FHTZeros.gg n t * FHTZeros.del n t *
      (((2 : ℤ) : ℝ) * (FHTZeros.gg n t * FHTZeros.del n t * gdv n t + ((-1 : ℤ) : ℝ) *
        (ggv n t * lgg n t + FHTZeros.gg n t * lggv n t)))) +
    ((-2 : ℤ) : ℝ) * (ggv n t * B7.lg5 n t + FHTZeros.gg n t * lg5v n t +
      (delv n t * Tn n t + FHTZeros.del n t * Tnv n t)) := by
  have u := up_ne t
  unfold fBv Tn Tnv gdv
  rw [lead_form h0 h1, leadv_form, av_form, Bg_form, avv_form, Bgv_form, lagg_form, laggv_form, tl_form, tlv_form,
    B7.lg_form, lgv_form, ex_inv]
  push_cast
  field_simp
  ring

theorem hB_cont : Continuous (hB n) := by
  have a := (av_po h0 h1).1
  have b := (b_po h0 h1).1
  have m := (mid_po h0 h1).1
  have l := (lead_po h0 h1).1
  unfold hB
  fun_prop
theorem hBv_cont : Continuous (hBv n) := by
  have a := (av_po h0 h1).1
  have b := (b_po h0 h1).1
  have a2 := (avv_po h0 h1).1
  have b2 := (Bgv_po h0 h1).1
  have m := (mid_po h0 h1).1
  have m2 := (midv_po h0 h1).1
  have l2 := (leadv_po h0 h1).1
  unfold hBv
  fun_prop
theorem fB_cont : Continuous (fB n) := by
  have a := (av_po h0 h1).1
  have b := (b_po h0 h1).1
  have l := (lead_po h0 h1).1
  have g := (lagg_po h0 h1).1
  have h := (lg_po h0 h1).1
  have s := (tl_po h0 h1).1
  unfold fB
  fun_prop
theorem fBv_cont : Continuous (fBv n) := by
  have a := (av_po h0 h1).1
  have b := (b_po h0 h1).1
  have a2 := (avv_po h0 h1).1
  have b2 := (Bgv_po h0 h1).1
  have l := (lead_po h0 h1).1
  have l2 := (leadv_po h0 h1).1
  have g := (lagg_po h0 h1).1
  have g2 := (laggv_po h0 h1).1
  have h := (lg_po h0 h1).1
  have h2 := (lgv_po h0 h1).1
  have s := (tl_po h0 h1).1
  have s2 := (tlv_po h0 h1).1
  unfold fBv
  fun_prop
end

/-! ### The objects of the program -/

structure Near9Is (n v : ℝ) (z : Near9) : Prop where
  X : NZ n v 2 z.X fun t => FHTZeros.gg n t * FHTZeros.del n t
  w : NZ n v 3 z.w (wn n)
  am : NZ n v 3 z.am (an n)
  X2 : NZ n v 4 z.X2 (gdv n)
  w2 : NZ n v 5 z.w2 (wnv n)
  am2 : NZ n v 5 z.am2 (anv n)
  T : NZ n v 5 z.T (Tn n)
  T2 : NZ n v 7 z.T2 (Tnv n)
  l5 : NZ n v 5 z.l5 (B7.lg5 n)
  l52 : NZ n v 7 z.l52 (lg5v n)
  m2 : NZ n v 4 z.m2 (mTwo n)
  m22 : NZ n v 6 z.m22 (mTwov n)
  Q : NZ n v 4 z.Q (Qn n)
  Q2 : NZ n v 6 z.Q2 (Qnv n)

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Fm.tl Fm.lg Fm.pr Fm.mul Fm.add Fm.sm
  Fm.at1 Fm.one Fm.uu Sc.mul Sc.add Sc.sm Sc.dbl Pl.co

/-- The variation of `lgg`, as the programs build it again. -/
theorem lg2_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {f : Five} (h : FiveIs n v f)
    {X X2 : Nm} (hX : NZ n v 2 X fun t => FHTZeros.gg n t * FHTZeros.del n t) (hX2 : NZ n v 4 X2 (gdv n)) :
    NZ n v 5 (((f.up.mul X).pr p 3).add ((f.up.mul X2).pr p 1)) (lggv n) := by
  have gc := (gg_cont h0).mul (del_cont h0)
  have gdc := gdv_cont h0 h1
  have ug1 : NZ n v 4 _ fun t => FHTZeros.up t * gdv n t := NZ.mul h0 hv h.up' hX2
  have ug2 : NZ n v 2 _ fun t => FHTZeros.up t * (FHTZeros.gg n t * FHTZeros.del n t) := NZ.mul h0 hv h.up' hX
  exact NZ.prs (F := fun y => Real.exp (2 * y) * pabv n y) h0 hv hp ug1 ug2 (up_cont.mul gc) (up_cont.mul gdc)
    (up_cont.mul (pabv_po h0 h1).1) (fun t => rfl) fun y y0 => by
      rw [pabv_near, qn_form h0 y0]
      show Real.exp (2 * y) * _ = _ * (Real.exp (2 * y) * _) + _ * (Real.exp (2 * y) * _)
      ring

theorem near9_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {f : Five} (h : FiveIs n v f)
    {g : DChain} (d : DIs n v g) : Near9Is n v (near9 p f g) := by
  have X : NZ n v 2 (near9 p f g).X fun t => FHTZeros.gg n t * FHTZeros.del n t := h.gd.low (Nat.zero_le 1)
  have de := h.del.low (Nat.zero_le 1)
  have lge := h.lg.low (Nat.zero_le 2)
  have cce := h.cc.low (Nat.zero_le 1)
  have x1 : NZ n v 4 _ _ := NZ.mul h0 hv d.gg de
  have x2 : NZ n v 4 _ _ := NZ.mul h0 hv h.gg d.del
  have X2 : NZ n v 4 (near9 p f g).X2 (gdv n) := NI.add hv x1 x2
  have w : NZ n v 3 (near9 p f g).w (wn n) := NZ.mul h0 hv h.gg X
  have w1 : NZ n v 5 _ _ := NZ.mul h0 hv d.gg X
  have w2 : NZ n v 5 _ _ := NZ.mul h0 hv h.gg X2
  have w' : NZ n v 5 (near9 p f g).w2 (wnv n) := NI.add hv w1 w2
  have am : NZ n v 3 (near9 p f g).am (an n) := NZ.mul h0 hv h.gg d.mid1
  have a1 : NZ n v 5 _ _ := NZ.mul h0 hv d.gg d.mid1
  have a2 : NZ n v 5 _ _ := NZ.mul h0 hv h.gg d.mid2
  have am' : NZ n v 5 (near9 p f g).am2 (anv n) := NI.add hv a1 a2
  have T : NZ n v 5 (near9 p f g).T (Tn n) :=
    (NI.add hv (NI.cst hv h.I3) (NI.sm hv (-1) (h.nu.low (Nat.zero_le 2)))).congr fun t _ => by
      unfold Tn
      push_cast
      ring
  have T2 : NZ n v 7 (near9 p f g).T2 (Tnv n) := (NI.add hv (NI.cst hv d.I3) (NI.sm hv (-1) d.nu)).congr fun t _ => by
    unfold Tnv
    push_cast
    ring
  have lg2 := lg2_is h0 h1 hv hp h X X2
  have t1 : NZ n v 6 _ fun t => ggv n t * lgg n t := NZ.mul h0 hv d.gg lge
  have t2 : NZ n v 6 _ fun t => FHTZeros.gg n t * lggv n t := NZ.mul h0 hv h.gg lg2
  have t3 : NZ n v 6 _ fun t => hhv n t * FHTZeros.del n t := NZ.mul h0 hv d.hh de
  have t4 : NZ n v 6 _ fun t => (intB n - FHTZeros.lam n t) * delv n t := NZ.mul h0 hv h.hh d.del
  have t5 : NZ n v 6 _ fun t => FHTZeros.gg n t * FHTZeros.del n t * gdv n t := NZ.mul h0 hv X X2
  have c32 : NZ n v 6 _ (cTv n) :=
    (NI.add hv (NI.sm hv (-8) (NI.add hv (NI.add hv t1 t2) (NI.add hv t3 t4))) (NI.sm hv 8 t5)).congr
        fun t _ => by
      rw [cTv_near h0 h1]
      push_cast
      ring
  have u3 : NZ n v 4 _ fun t => FHTZeros.up t * cT n t := NZ.mul h0 hv h.up' cce
  have u32 : NZ n v 6 _ fun t => FHTZeros.up t * cTv n t := NZ.mul h0 hv h.up' c32
  have l5 : NZ n v 5 (near9 p f g).l5 (B7.lg5 n) :=
    (NI.pr h0 hv hp u3 (up_cont.mul (cT_cont h0 h1)) (fun t => rfl) fun y => by
      rw [B7.cThree_eq]
      show Real.exp (2 * y) * _ = _ * (Real.exp (2 * y) * _)
      ring).low (Nat.zero_le _)
  have l52 : NZ n v 7 (near9 p f g).l52 (lg5v n) :=
    NZ.prs (F := fun y => Real.exp (2 * y) * cThreev n y) h0 hv hp u32 u3 (up_cont.mul (cT_cont h0 h1))
      (up_cont.mul (cTv_cont h0 h1)) (up_cont.mul (cThreev_po h0 h1).1) (fun t => rfl) fun y y0 => by
        rw [cThreev_split, qn_form h0 y0]
        show Real.exp (2 * y) * _ = _ * (Real.exp (2 * y) * _) + _ * (Real.exp (2 * y) * _)
        ring
  have uh : NZ n v 3 _ (hB n) := (NZ.mul (m := 3) h0 hv h.up'
    (NI.add hv (NI.sm hv (-8) (NI.add hv am h.hh)) (NI.sm hv 4 w))).congr fun t _ => (hB_near h0 h1 t).symm
  have uh2 : NZ n v 5 _ (hBv n) := (NZ.mul (m := 5) h0 hv h.up'
    (NI.add hv (NI.sm hv (-8) (NI.add hv am' d.hh)) (NI.sm hv 4 w'))).congr fun t _ => (hBv_near t).symm
  have m2 : NZ n v 4 (near9 p f g).m2 (mTwo n) :=
    (NI.pr h0 hv hp uh (hB_cont h0 h1) (fun t => rfl) fun y => by
      unfold hTwo hB
      ring).low (Nat.zero_le _)
  have m22 : NZ n v 6 (near9 p f g).m22 (mTwov n) :=
    NZ.prs (F := hTwov n) h0 hv hp uh2 uh (hB_cont h0 h1) (hBv_cont h0 h1) (hTwov_po h0 h1).1 (fun t => rfl)
      fun y y0 => by
        unfold hTwov
        rw [qn_form h0 y0]
  have gl : NZ n v 4 _ _ := NZ.mul h0 hv h.gg lge
  have Q : NZ n v 4 (near9 p f g).Q (Qn n) := (NI.add hv (NI.sm hv 8 gl) m2).congr fun t _ => by
    unfold Qn
    push_cast
    ring
  have Q2 : NZ n v 6 (near9 p f g).Q2 (Qnv n) :=
    (NI.add hv (NI.sm hv 8 (NI.add hv t1 t2)) m22).congr fun t _ => by
      unfold Qnv
      push_cast
      ring
  exact ⟨X, w, am, X2, w', am', T, T2, l5, l52, m2, m22, Q, Q2⟩

theorem near9c_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {f : Five} (h : FiveIs n v f)
    {g : DChain} (d : DIs n v g) {z : Near9} (N : Near9Is n v z) :
    NZ n v 6 (near9c p f g z).1 (fB n) ∧ NZ n v 8 (near9c p f g z).2 (fBv n) := by
  have de := h.del.low (Nat.zero_le 1)
  have lge := h.lg.low (Nat.zero_le 2)
  have lg2 := lg2_is h0 h1 hv hp h N.X N.X2
  have dX : NZ n v 3 _ _ := NZ.mul h0 hv de N.X
  have s := NI.add hv lge (NI.sm hv (-1) dX)
  have dX1 : NZ n v 5 _ _ := NZ.mul h0 hv d.del N.X
  have dX2 : NZ n v 5 _ _ := NZ.mul h0 hv de N.X2
  have s2 := NI.add hv lg2 (NI.sm hv (-1) (NI.add hv dX1 dX2))
  have XX : NZ n v 4 _ _ := NZ.mul h0 hv N.X N.X
  have gl : NZ n v 4 _ _ := NZ.mul h0 hv h.gg lge
  have r := NI.add hv XX (NI.sm hv (-2) gl)
  have XX2 : NZ n v 6 _ _ := NZ.mul h0 hv N.X N.X2
  have gl1 : NZ n v 6 _ _ := NZ.mul h0 hv d.gg lge
  have gl2 : NZ n v 6 _ _ := NZ.mul h0 hv h.gg lg2
  have r2 := NI.sm hv 2 (NI.add hv XX2 (NI.sm hv (-1) (NI.add hv gl1 gl2)))
  constructor
  · have a : NZ n v 6 _ _ := NZ.mul h0 hv h.hh s
    have b : NZ n v 6 _ _ := NZ.mul h0 hv N.X r
    have c : NZ n v 6 _ _ := NZ.mul h0 hv h.gg N.l5
    have e : NZ n v 6 _ _ := NZ.mul h0 hv de N.T
    exact (NI.add hv (NI.add hv (NI.sm hv 16 a) (NI.sm hv 8 b)) (NI.sm hv (-2) (NI.add hv c e))).congr
      fun t _ => (fB_near h0 h1 t).symm
  · have a1 : NZ n v 8 _ _ := NZ.mul h0 hv d.hh s
    have a2 : NZ n v 8 _ _ := NZ.mul h0 hv h.hh s2
    have b1 : NZ n v 8 _ _ := NZ.mul h0 hv N.X2 r
    have b2 : NZ n v 8 _ _ := NZ.mul h0 hv N.X r2
    have c1 : NZ n v 8 _ _ := NZ.mul h0 hv d.gg N.l5
    have c2 : NZ n v 8 _ _ := NZ.mul h0 hv h.gg N.l52
    have e1 : NZ n v 8 _ _ := NZ.mul h0 hv d.del N.T
    have e2 : NZ n v 8 _ _ := NZ.mul h0 hv de N.T2
    exact (NI.add hv (NI.add hv (NI.sm hv 16 (NI.add hv a1 a2)) (NI.sm hv 8 (NI.add hv b1 b2)))
      (NI.sm hv (-2) (NI.add hv (NI.add hv c1 c2) (NI.add hv e1 e2)))).congr
      fun t _ => (fBv_near h0 h1 t).symm

/-! ### The functions of order 7 -/

structure NineIs (n v : ℝ) (h : NineF) : Prop where
  nu : NZ n v 9 h.nu (nu9 n)
  I : SI n v 9 h.I (dG n)
  m2 : FI n v (4 * n + 2) 4 h.m2 (mTwo n)
  m22 : FI n v (6 * n + 4) 6 h.m22 (mTwov n)
  t72 : FI n v (9 * n + 2) 9 h.t72 (tsv n)
  c6 : SI n v 0 h.c6 (Real.cos (6 * (Real.pi * n)))
  c7 : SI n v 0 h.c7 (Real.cos (7 * (Real.pi * n)))

set_option maxHeartbeats 1000000 in
theorem nine_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {f : Five} (F : FiveIs n v f)
    {g : DChain} (D : DIs n v g) {z : Near9} (N : Near9Is n v z) (c : CellE) : NineIs n v (nine p f g z c) := by
  have e1 := F.ex.at1 hv
  obtain ⟨cc1, cc2⟩ := near9c_is h0 h1 hv hp F D N
  have x1 : NZ n v 6 _ fun t => ex t * fB n t := NZ.mul h0 hv F.ex cc1
  have x2 : NZ n v 8 _ fun t => ex t * fBv n t := NZ.mul h0 hv F.ex cc2
  have nu : NZ n v 9 (nine p f g z c).nu (nu9 n) :=
    NZ.prs (F := fun y => ex y * cFv n y) h0 hv hp x2 x1 (ex_cont.mul (fB_cont h0 h1)) (ex_cont.mul (fBv_cont h0 h1))
      (ex_cont.mul (cFv_po h0 h1).1) (fun t => rfl) fun y y0 => by
        unfold cFv
        rw [qn_form h0 y0]
        ring
  have t := F.ab
  have t2 : FI n v (4 * n + 2) 4 _ _ := FI.add hv (FI.mu hv D.a F.b (by ring)) (FI.mu hv F.a D.b (by ring))
  have al : FI n v (4 * n) 4 _ _ := FI.mu hv F.a F.lagg (by ring)
  have al2 : FI n v (6 * n + 2) 6 _ _ := FI.add hv (FI.mu hv D.a F.lagg (by ring)) (FI.mu hv F.a D.lagg (by ring))
  have tt : FI n v (4 * n) 4 _ _ := FI.mu hv t t (by ring)
  have tt2 : FI n v (6 * n + 2) 6 _ _ := FI.mu hv t t2 (by ring)
  have lb : FI n v (4 * n) 4 _ _ := FI.mu hv F.lead F.b (by ring)
  have lb2 : FI n v (6 * n + 2) 6 _ _ := FI.add hv (FI.mu hv D.lead F.b (by ring)) (FI.mu hv F.lead D.b (by ring))
  have c3f : FI n v (4 * n) 4 _ (cT n) :=
    (FI.add hv (FI.sm hv (-8) (FI.add hv al lb)) (FI.sm hv 4 tt)).congr fun t _ => by
      unfold cT
      push_cast
      ring
  have c3g : FI n v (6 * n + 2) 6 _ (cTv n) :=
    (FI.add hv (FI.sm hv (-8) (FI.add hv al2 lb2)) (FI.sm hv 8 tt2)).congr fun t _ => by
      unfold cTv
      push_cast
      ring
  have l5 : FI n v (5 * n) 5 (nine p f g z c).l5 (FHTNum.lg n) :=
    (FI.lg hv hp c3f (by push_cast; ring) (by linarith)
      (show SI n v 5 _ (FHTNum.lg n (5 / 4)) from SI.mu hv e1 (N.l5.at1 hv))
      (fun t _ => (lg_der h0 h1 t).congr_deriv (by rw [B7.cThree_eq]))).pw (by ring)
  have l52 : FI n v (7 * n + 2) 7 (nine p f g z c).l52 (lgv n) :=
    (FI.lg hv hp (FI.add hv (c3f.shift.pw (by ring)) c3g) (by push_cast; ring) (by linarith)
      (show SI n v 7 _ (lgv n (5 / 4)) from SI.mu hv e1 (N.l52.at1 hv))
      (fun t t0 => (Lg_der (cThreev_po h0 h1) t).congr_deriv (by
        rw [cThreev_split, qn_split h0 t0]
        show _ - 2 * lgv n t = _ - 2 * lgv n t
        ring))).pw (by ring)
  have w : FI n v (3 * n) 3 _ _ := FI.mu hv F.a t (by ring)
  have w2 : FI n v (5 * n + 2) 5 _ _ := FI.add hv (FI.mu hv D.a t (by ring)) (FI.mu hv F.a t2 (by ring))
  have hf : FI n v (3 * n + 1) 3 _ (hB n) :=
    (FI.add hv (FI.uu hv (FI.add hv (FI.sm hv 4 w) (FI.sm hv (-8) F.lead)) (l' := 3 * n + 1) (by ring))
      (FI.sm hv (-8) (FI.mu hv F.a F.mid (by ring)))).congr fun t _ => by
        unfold hB
        push_cast
        ring
  have amv : FI n v (5 * n + 3) 5 _ _ := FI.add hv (FI.mu hv D.a F.mid (by ring)) (FI.mu hv F.a D.mid (by ring))
  have hg : FI n v (5 * n + 3) 5 _ (hBv n) :=
    (FI.add hv (FI.uu hv (FI.add hv (FI.sm hv 4 w2) (FI.sm hv (-8) D.lead)) (l' := 5 * n + 3) (by ring))
      (FI.sm hv (-8) amv)).congr fun t _ => by
        unfold hBv
        push_cast
        ring
  have m2 : FI n v (4 * n + 2) 4 (nine p f g z c).m2 (mTwo n) :=
    (FI.pr hv h0 hp hf (by push_cast; ring) (N.m2.at1 hv) fun t _ => (mTwo_der h0 h1 t).congr_deriv (by
      unfold hTwo hB
      ring)).pw (by ring)
  have m22 : FI n v (6 * n + 4) 6 (nine p f g z c).m22 (mTwov n) :=
    (FI.pr hv h0 hp (FI.add hv (hf.shift.pw (by ring)) hg) (by push_cast; ring) (N.m22.at1 hv)
      fun t t0 => (mTwov_der h0 h1 t).congr_deriv (by
        unfold hTwov
        rw [qn_split h0 t0]
        ring)).pw (by ring)
  have s : FI n v (3 * n) 3 _ _ := FI.add hv F.lagg (FI.sm hv (-1) (FI.mu hv t F.b (by ring)))
  have s2 : FI n v (5 * n + 2) 5 _ _ := FI.add hv D.lagg
    (FI.sm hv (-1) (FI.add hv (FI.mu hv t2 F.b (by ring)) (FI.mu hv t D.b (by ring))))
  have r := FI.add hv tt (FI.sm hv (-2) al)
  have r2 := FI.sm hv 2 (FI.add hv tt2 (FI.sm hv (-1) al2))
  have c7f : FI n v (6 * n) 6 _ (fB n) := (FI.add hv (FI.add hv (FI.sm hv 16 (FI.mu hv F.lead s (by ring)))
    (FI.sm hv 8 (FI.mu hv t r (by ring)))) (FI.sm hv (-2) (FI.add hv (FI.mu hv F.a l5 (by ring))
      (FI.mu hv F.b F.tl (by ring))))).congr fun t _ => by
      unfold fB
      push_cast
      ring
  have c7g : FI n v (8 * n + 2) 8 _ (fBv n) := (FI.add hv (FI.add hv
    (FI.sm hv 16 (FI.add hv (FI.mu hv D.lead s (by ring)) (FI.mu hv F.lead s2 (by ring))))
    (FI.sm hv 8 (FI.add hv (FI.mu hv t2 r (by ring)) (FI.mu hv t r2 (by ring)))))
    (FI.sm hv (-2) (FI.add hv (FI.add hv (FI.mu hv D.a l5 (by ring)) (FI.mu hv F.a l52 (by ring)))
      (FI.add hv (FI.mu hv D.b F.tl (by ring)) (FI.mu hv F.b D.tl (by ring)))))).congr fun t _ => by
      unfold fBv
      push_cast
      ring
  have t72 : FI n v (9 * n + 2) 9 (nine p f g z c).t72 (tsv n) :=
    (FI.tl hv hp (FI.add hv (c7f.shift.pw (by ring)) c7g) (by push_cast; ring)
      (fun t t0 => (Tl_der (cFv_po h0 h1) t).congr_deriv (by
        unfold cFv
        rw [qn_split h0 t0]
        show 2 * tsv n t - _ = 2 * tsv n t - _
        ring)) (tsv_po h0 h1)).pw (by ring)
  have I : SI n v 9 (nine p f g z c).I (dG n) :=
    (SI.add hv (SI.mu hv e1 t72.at1) (nu.at1 hv)).congr (by
      rw [tsv_form]
      linear_combination (dG n - nu9 n (5 / 4)) * ex_up (5 / 4))
  have cs : ∀ k : ℝ, Real.cos ((k + 1) * (Real.pi * n)) = 2 * (Real.cos (k * (Real.pi * n)) * Real.cos (Real.pi * n)) -
      Real.cos ((k - 1) * (Real.pi * n)) := fun k => by
    rw [show (k + 1) * (Real.pi * n) = k * (Real.pi * n) + Real.pi * n by ring,
      show (k - 1) * (Real.pi * n) = k * (Real.pi * n) - Real.pi * n by ring, Real.cos_add, Real.cos_sub]
    ring
  have c6 : SI n v 0 (nine p f g z c).c6 (Real.cos (6 * (Real.pi * n))) :=
    (SI.add hv (SI.sm hv 2 (SI.mu (m := 0) hv D.c5 F.c1)) (SI.sm hv (-1) D.c4)).congr (by
      have := cs 5
      norm_num at this
      rw [this]
      push_cast
      ring)
  have c7 : SI n v 0 (nine p f g z c).c7 (Real.cos (7 * (Real.pi * n))) :=
    (SI.add hv (SI.sm hv 2 (SI.mu (m := 0) hv c6 F.c1)) (SI.sm hv (-1) D.c5)).congr (by
      have := cs 6
      norm_num at this
      rw [this]
      push_cast
      ring)
  exact ⟨nu, I, m2, m22, t72, c6, c7⟩

end FHTZeros.TM
