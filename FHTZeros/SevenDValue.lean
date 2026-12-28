import FHTZeros.SevenDChain

/-!
# The value of D₇

`dscell_ne`: if the number of the program is not zero, then the finite part of the integrand of D₇ is not zero.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ} {f : Five} {g : DChain}

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Nm.val Nm.sc Fm.tl Fm.lg Fm.pr Fm.mul
  Fm.add Fm.sm Fm.sc Fm.int Fm.at1 Fm.one Fm.uu Sc.mul Sc.add Sc.sm Sc.dbl Sc.nu Pl.co

/-! ### The numbers in front -/

noncomputable def vY1 (n : ℝ) : ℝ := Real.cos (7 * (Real.pi * n)) * -dJ n +
  Real.cos (6 * (Real.pi * n)) * (8 * (Kg n * (Kgv n * intB n + Kg n * intBv n))) +
  Real.cos (5 * (Real.pi * n)) * (6 * (Kg n ^ 4 * Kgv n)) +
  Real.cos (4 * (Real.pi * n)) * (16 * (intB n * Kg n * Kgv n)) +
  Real.cos (3 * (Real.pi * n)) * (4 * (Kg n ^ 4 * Kgv n)) +
  Real.cos (2 * (Real.pi * n)) * (4 * (intBv n * Kg n ^ 2))
noncomputable def vA (n : ℝ) : ℝ := Real.cos (5 * (Real.pi * n)) * dFive n +
  Real.cos (4 * (Real.pi * n)) * (8 * (intB n * Kg n ^ 2)) + Real.cos (3 * (Real.pi * n)) * (2 * Kg n ^ 5) +
  Real.cos (2 * (Real.pi * n)) * (4 * (intB n * Kg n ^ 2))
noncomputable def vY2 (n : ℝ) : ℝ := Real.cos (5 * (Real.pi * n)) * (2 * intBv n) +
  (2 * Real.cos (4 * (Real.pi * n)) + Real.cos (2 * (Real.pi * n))) * (Kg n ^ 2 * Kgv n)
noncomputable def vB (n : ℝ) : ℝ := Real.cos (3 * (Real.pi * n)) * (2 * intB n) +
  Real.cos (2 * (Real.pi * n)) * Kg n ^ 3

/-- The integrand of D₇, sorted by the functions. -/
noncomputable def dsev (n t : ℝ) : ℝ := vY1 n * (ex t * av n t ^ 2) + vA n * (2 * (ex t * av n t * avv n t)) +
  (vY2 n * xx n t + vB n * xxv n t) + (Real.cos (3 * (Real.pi * n)) * Kgv n * yy n t +
    Real.cos (Real.pi * n) * Kg n * yyv n t) + tsv n t

theorem tlv_zero' (n : ℝ) : tlv n 0 = dJ n := by
  rw [tlv_form]
  unfold nuuv up
  simp

theorem dsev_eq (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : dSevenDensity n t = dsev n t := by
  rw [d_seven_phases h0 h1 ht, tlv_zero']
  unfold dsev vY1 vA vY2 vB
  ring

section
variable (hv : |v| ≤ 1) (F : FiveIs n v f) (D : DIs n v g)
include hv F D

theorem eY1_is {h : NineF} (N : NineIs n v h) : SI n v 7 (eY1 f g h) (vY1 n) := by
  have K2 : SI n v 2 _ _ := SI.mu hv F.K F.K
  have KI : SI n v 6 _ _ := SI.add hv (SI.mu hv D.K F.I) (SI.mu hv F.K D.I)
  have K3 : SI n v 3 _ _ := SI.mu hv K2 F.K
  have KK : SI n v 4 _ _ := SI.mu hv F.K D.K
  have K4 : SI n v 7 _ _ := SI.mu hv K3 KK
  have a0 : SI n v 7 _ _ := SI.mu hv K2 D.I
  have a : SI n v 7 _ _ := SI.mu hv F.c2 a0
  have b : SI n v 7 _ _ := SI.mu hv F.c3 K4
  have c0 : SI n v 6 _ _ := SI.mu hv F.I D.K
  have c1 : SI n v 7 _ _ := SI.mu hv F.K c0
  have c : SI n v 7 _ _ := SI.mu hv D.c4 c1
  have d : SI n v 7 _ _ := SI.mu hv D.c5 K4
  have e0 : SI n v 7 _ _ := SI.mu hv F.K KI
  have e : SI n v 7 _ _ := SI.mu hv N.c6 e0
  have k : SI n v 7 _ _ := SI.mu hv N.c7 D.I3
  exact (SI.add hv (SI.add hv (SI.add hv (SI.sm hv 4 a) (SI.sm hv 4 b)) (SI.add hv (SI.sm hv 16 c) (SI.sm hv 6 d)))
    (SI.add hv (SI.sm hv 8 e) (SI.sm hv (-1) k))).congr (by
      unfold vY1
      push_cast
      ring)
theorem eA_is : SI n v 5 (eA f g) (vA n) := by
  have K2 : SI n v 2 _ _ := SI.mu hv F.K F.K
  have IK : SI n v 5 _ _ := SI.mu hv F.I K2
  have K3 : SI n v 3 _ _ := SI.mu hv K2 F.K
  have K5 : SI n v 5 _ _ := SI.mu hv K3 K2
  have a : SI n v 5 _ _ := SI.mu hv D.c5 F.I3
  have b : SI n v 5 _ _ := SI.mu hv D.c4 IK
  have c : SI n v 5 _ _ := SI.mu hv F.c3 K5
  have d : SI n v 5 _ _ := SI.mu hv F.c2 IK
  exact (SI.add hv (SI.add hv (SI.sm hv (-1) a) (SI.sm hv 8 b)) (SI.add hv (SI.sm hv 2 c) (SI.sm hv 4 d))).congr (by
    unfold vA
    push_cast
    ring)
theorem eY2_is : SI n v 5 (eY2 f g) (vY2 n) := by
  have KK : SI n v 4 _ _ := SI.mu hv F.K D.K
  have K3 : SI n v 5 _ _ := SI.mu hv F.K KK
  have a : SI n v 5 _ _ := SI.mu hv (SI.add hv F.c2 (SI.sm hv 2 D.c4)) K3
  have b : SI n v 5 _ _ := SI.mu hv D.c5 D.I
  exact (SI.add hv a (SI.sm hv 2 b)).congr (by
    unfold vY2
    push_cast
    ring)
omit D in
theorem eB_is : SI n v 3 (eB f) (vB n) := by
  have KK : SI n v 2 _ _ := SI.mu hv F.K F.K
  have K3 : SI n v 3 _ _ := SI.mu hv F.K KK
  have a : SI n v 3 _ _ := SI.mu hv F.c3 F.I
  have b : SI n v 3 _ _ := SI.mu hv F.c2 K3
  exact (SI.add hv (SI.sm hv 2 a) b).congr (by
    unfold vB
    push_cast
    ring)
end

/-! ### Near the bang -/

noncomputable def nE (n t : ℝ) : ℝ := 2 * (intB n - FHTZeros.lam n t) + (an n t - wn n t)
noncomputable def nEv (n t : ℝ) : ℝ := 2 * hhv n t + (anv n t - wnv n t)
noncomputable def nH (n t : ℝ) : ℝ := intB n - FHTZeros.lam n t
noncomputable def nY3 (n t : ℝ) : ℝ := nH n t * (8 * nH n t + (-24 * wn n t + 16 * an n t)) +
  wn n t * (10 * wn n t - 8 * an n t) - FHTZeros.gg n t * (FHTZeros.gg n t * Qn n t + 2 * Tn n t)
noncomputable def nY3v (n t : ℝ) : ℝ := hhv n t * (16 * nH n t + (-24 * wn n t + 16 * an n t)) +
  wnv n t * (20 * wn n t + (-24 * nH n t - 8 * an n t)) + anv n t * (16 * nH n t - 8 * wn n t) -
  2 * (ggv n t * (FHTZeros.gg n t * Qn n t + Tn n t)) -
  FHTZeros.gg n t * (FHTZeros.gg n t * Qnv n t + 2 * Tnv n t)
noncomputable def nD7 (n t : ℝ) : ℝ := FHTZeros.up t * (vY1 n * (FHTZeros.gg n t * FHTZeros.gg n t) +
  vA n * (2 * (FHTZeros.gg n t * ggv n t)) + (vY2 n * (4 * (FHTZeros.gg n t * nE n t)) +
    vB n * (4 * (ggv n t * nE n t + FHTZeros.gg n t * nEv n t))) +
  (Real.cos (3 * (Real.pi * n)) * Kgv n * nY3 n t + Real.cos (Real.pi * n) * Kg n * nY3v n t) + (dG n - nu9 n t))

section
variable (h0 : 0 < n) (h1 : n < 1)
include h0 h1

theorem xx_near (t : ℝ) : xx n t = FHTZeros.up t * (4 * (FHTZeros.gg n t * nE n t)) := by
  have u := up_ne t
  unfold xx nE an wn
  rw [lead_form h0 h1, av_form, Bg_form, ex_inv]
  field_simp
  ring
theorem xxv_near (t : ℝ) : xxv n t = FHTZeros.up t * (4 * (ggv n t * nE n t + FHTZeros.gg n t * nEv n t)) := by
  have u := up_ne t
  unfold xxv nE nEv an wn anv wnv gdv
  rw [lead_form h0 h1, leadv_form, av_form, Bg_form, avv_form, Bgv_form, ex_inv]
  field_simp
  ring
theorem yy_near (t : ℝ) : yy n t = FHTZeros.up t * nY3 n t := by
  have u := up_ne t
  unfold yy nY3 nH an wn Qn Tn
  rw [lead_form h0 h1, av_form, Bg_form, lagg_form, tl_form, ex_inv]
  field_simp
  ring
theorem yyv_near (t : ℝ) : yyv n t = FHTZeros.up t * nY3v n t := by
  have u := up_ne t
  unfold yyv nY3v nH an wn anv wnv gdv Qn Tn Qnv Tnv
  rw [lead_form h0 h1, leadv_form, av_form, Bg_form, avv_form, Bgv_form, lagg_form, laggv_form, tl_form, tlv_form,
    ex_inv]
  field_simp
  ring
theorem nD7_eq (t : ℝ) : nD7 n t = dsev n t := by
  have u := up_ne t
  have a : ex t * av n t ^ 2 = FHTZeros.up t * (FHTZeros.gg n t * FHTZeros.gg n t) := by
    rw [av_form, ex_inv]
    field_simp
  have b : ex t * av n t * avv n t = FHTZeros.up t * (FHTZeros.gg n t * ggv n t) := by
    rw [av_form, avv_form, ex_inv]
    field_simp
  unfold dsev nD7
  rw [xx_near h0 h1, xxv_near h0 h1, yy_near h0 h1, yyv_near h0 h1, tsv_form, a, b]
  ring

theorem dsev_cont : Continuous (dsev n) := by
  have a := (av_po h0 h1).1
  have a2 := (avv_po h0 h1).1
  have b := (xx_po h0 h1).1
  have c := (xxv_po h0 h1).1
  have d := (yy_po h0 h1).1
  have e := (yyv_po h0 h1).1
  have k := (tsv_po h0 h1).1
  have l := ex_cont
  unfold dsev
  fun_prop

theorem dNear7_is (hv : |v| ≤ 1) (F : FiveIs n v f) (D : DIs n v g) {z : Near9} (N : Near9Is n v z) {h : NineF}
    (H : NineIs n v h) : NZ n v 9 (dNear7 f g z h) (dsev n) := by
  have y1 : NZ n v 2 _ _ := NZ.mul h0 hv F.gg F.gg
  have y12 : NZ n v 4 _ _ := NZ.mul h0 hv F.gg D.gg
  have e : NZ n v 3 _ (nE n) :=
    (NI.add hv (NI.sm hv 2 F.hh) (NI.add hv N.am (NI.sm hv (-1) N.w))).congr fun t _ => by
      unfold nE
      push_cast
      ring
  have e2 : NZ n v 5 _ (nEv n) :=
    (NI.add hv (NI.sm hv 2 D.hh) (NI.add hv N.am2 (NI.sm hv (-1) N.w2))).congr fun t _ => by
      unfold nEv
      push_cast
      ring
  have y2 : NZ n v 4 _ _ := NZ.mul h0 hv F.gg e
  have y22 : NZ n v 6 _ _ := NZ.mul h0 hv D.gg e
  have y22' : NZ n v 6 _ _ := NZ.mul h0 hv F.gg e2
  have gQ : NZ n v 5 _ _ := NZ.mul h0 hv F.gg N.Q
  have a1 : NZ n v 6 _ _ := NZ.mul h0 hv F.hh
    (NI.add hv (NI.sm hv 8 F.hh) (NI.add hv (NI.sm hv (-24) N.w) (NI.sm hv 16 N.am)))
  have a2 : NZ n v 6 _ _ := NZ.mul h0 hv N.w (NI.add hv (NI.sm hv 10 N.w) (NI.sm hv (-8) N.am))
  have a3 : NZ n v 6 _ _ := NZ.mul h0 hv F.gg (NI.add hv gQ (NI.sm hv 2 N.T))
  have y3 : NZ n v 6 _ (nY3 n) := (NI.add hv (NI.add hv a1 a2) (NI.sm hv (-1) a3)).congr fun t _ => by
    unfold nY3 nH
    push_cast
    ring
  have b1 : NZ n v 8 _ _ := NZ.mul h0 hv D.hh
    (NI.add hv (NI.sm hv 16 F.hh) (NI.add hv (NI.sm hv (-24) N.w) (NI.sm hv 16 N.am)))
  have b2 : NZ n v 8 _ _ := NZ.mul h0 hv N.w2
    (NI.add hv (NI.sm hv 20 N.w) (NI.add hv (NI.sm hv (-24) F.hh) (NI.sm hv (-8) N.am)))
  have b3 : NZ n v 8 _ _ := NZ.mul h0 hv N.am2 (NI.add hv (NI.sm hv 16 F.hh) (NI.sm hv (-8) N.w))
  have b4 : NZ n v 8 _ _ := NZ.mul h0 hv D.gg (NI.add hv gQ N.T)
  have gQ2 : NZ n v 7 _ _ := NZ.mul h0 hv F.gg N.Q2
  have b5 : NZ n v 8 _ _ := NZ.mul h0 hv F.gg (NI.add hv gQ2 (NI.sm hv 2 N.T2))
  have y32 : NZ n v 8 _ (nY3v n) := (NI.add hv (NI.add hv (NI.add hv b1 b2) b3)
    (NI.add hv (NI.sm hv (-2) b4) (NI.sm hv (-1) b5))).congr fun t _ => by
      unfold nY3v nH
      push_cast
      ring
  have k3 : SI n v 3 _ _ := SI.mu hv F.c3 D.K
  have k1 : SI n v 1 _ _ := SI.mu hv F.c1 F.K
  have s1 : NZ n v 9 _ _ := NZ.sc h0 hv (eY1_is hv F D H) y1
  have s2 : NZ n v 9 _ _ := NZ.sc h0 hv (eA_is hv F D) (NI.sm hv 2 y12)
  have s3 : NZ n v 9 _ _ := NZ.sc h0 hv (eY2_is hv F D) (NI.sm hv 4 y2)
  have s4 : NZ n v 9 _ _ := NZ.sc h0 hv (eB_is hv F) (NI.sm hv 4 (NI.add hv y22 y22'))
  have s5 : NZ n v 9 _ _ := NZ.sc h0 hv k3 y3
  have s6 : NZ n v 9 _ _ := NZ.sc h0 hv k1 y32
  have s7 := NI.add hv (NI.cst hv H.I) (NI.sm hv (-1) H.nu)
  refine (NZ.mul (m := 9) h0 hv F.up' (NI.add hv (NI.add hv (NI.add hv (NI.add hv s1 s2) (NI.add hv s3 s4))
    (NI.add hv s5 s6)) s7)).congr fun t _ => ?_
  rw [← nD7_eq h0 h1]
  unfold nD7
  push_cast
  ring
end

/-- Outside the collisions no word has the critical exponent of D₇. -/
theorem no_word9 (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7, 8, 9] n) (j m : ℕ) (mj : m ≤ j) :
    (((j : ℕ) - 6 : ℤ) : ℝ) + ((m : ℕ) - 9 : ℤ) * n ≠ 0 := by
  intro e
  push_cast at e
  by_cases c : m ≤ 7
  · refine hF (9 - m) (by simp; omega) ((j : ℤ) - 6) ?_
    push_cast [Nat.cast_sub (by omega : m ≤ 9)]
    linarith
  · by_cases d : m = 8
    · rw [d] at e
      push_cast at e
      have b : (j : ℝ) < (7 : ℝ) := by linarith
      have b' : j < 7 := by exact_mod_cast b
      omega
    · have k : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 9 ≤ m)
      have k' : (9 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 9 ≤ j)
      have p := mul_nonneg (sub_nonneg.2 k) h0.le
      linarith

/-! ### Far out -/


theorem dFar7_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (F : FiveIs n v f)
    (D : DIs n v g) {h : NineF} (H : NineIs n v h) (c : CellE) (gt : (dFar7 f g h p c).g = true) :
    ∃ U, Fp (9 * (n + 1)) (fun s => if s ≤ 1 then 0 else ht n 9 (dsev n) s) U ∧ (dFar7 f g h p c).Is v U := by
  obtain ⟨g1, g2⟩ := Sc.add_g gt
  obtain ⟨g3, g4⟩ := Sc.add_g g1
  obtain ⟨h_1, h_2⟩ := Sc.add_g g3
  obtain ⟨h_3, h_4⟩ := Sc.add_g g4
  obtain ⟨g5, h_7⟩ := Sc.add_g g2
  obtain ⟨h_5, h_6⟩ := Sc.add_g g5
  have w : FI n v (3 * n) 3 _ _ := FI.mu hv F.a F.ab (by ring)
  have t2 : FI n v (4 * n + 2) 4 _ _ := FI.add hv (FI.mu hv D.a F.b (by ring)) (FI.mu hv F.a D.b (by ring))
  have w2 : FI n v (5 * n + 2) 5 _ _ := FI.add hv (FI.mu hv D.a F.ab (by ring)) (FI.mu hv F.a t2 (by ring))
  have am : FI n v (3 * n + 1) 3 _ _ := FI.mu hv F.a F.mid (by ring)
  have am2 : FI n v (5 * n + 3) 5 _ _ := FI.add hv (FI.mu hv D.a F.mid (by ring)) (FI.mu hv F.a D.mid (by ring))
  have e := FI.add hv (FI.uu hv (FI.add hv (FI.sm hv 2 F.lead) (FI.sm hv (-1) w)) (l' := 3 * n + 1) (by ring)) am
  have e2 := FI.add hv (FI.uu hv (FI.add hv (FI.sm hv 2 D.lead) (FI.sm hv (-1) w2)) (l' := 5 * n + 3) (by ring)) am2
  have ag : FI n v (4 * n) 4 _ _ := FI.mu hv F.a F.lagg (by ring)
  have ag2 : FI n v (6 * n + 2) 6 _ _ := FI.add hv (FI.mu hv D.a F.lagg (by ring)) (FI.mu hv F.a D.lagg (by ring))
  have aag : FI n v (5 * n) 5 _ _ := FI.mu hv F.a ag (by ring)
  have aag2 : FI n v (7 * n + 2) 7 _ _ := FI.mu hv F.a ag2 (by ring)
  have ll : FI n v (6 * n) 6 _ _ := FI.mu hv F.lead (FI.add hv (FI.sm hv 8 F.lead) (FI.sm hv (-24) w)) (by ring)
  have ww : FI n v (6 * n) 6 _ _ := FI.mu hv w w (by ring)
  have at1 : FI n v (6 * n) 6 _ _ := FI.mu hv F.a (FI.add hv (FI.sm hv 4 aag) F.tl) (by ring)
  have y30 := FI.add hv (FI.add hv ll (FI.sm hv 10 ww)) (FI.sm hv (-2) at1)
  have y31 : FI n v (6 * n + 1) 6 _ _ :=
    FI.mu hv am (FI.add hv (FI.sm hv 16 F.lead) (FI.sm hv (-8) w)) (by ring)
  have m2 : FI n v (5 * n + 2) 5 _ _ := FI.mu hv F.a H.m2 (by ring)
  have m2' : FI n v (6 * n + 2) 6 _ _ := FI.mu hv F.a m2 (by ring)
  have y3 := FI.add hv
    (FI.uu hv (FI.add hv (FI.uu hv y30 (l' := 6 * n + 1) (by ring)) y31) (l' := 6 * n + 2) (by ring))
    (FI.sm hv (-1) m2')
  have q1 : FI n v (8 * n + 2) 8 _ _ :=
    FI.mu hv D.lead (FI.add hv (FI.sm hv 16 F.lead) (FI.sm hv (-24) w)) (by ring)
  have q2 : FI n v (8 * n + 2) 8 _ _ :=
    FI.mu hv w2 (FI.add hv (FI.sm hv 20 w) (FI.sm hv (-24) F.lead)) (by ring)
  have q3 : FI n v (8 * n + 2) 8 _ _ := FI.mu hv D.a (FI.add hv (FI.sm hv 8 aag) F.tl) (by ring)
  have q4 : FI n v (8 * n + 2) 8 _ _ := FI.mu hv F.a (FI.add hv (FI.sm hv 4 aag2) D.tl) (by ring)
  have y40 := FI.add hv (FI.add hv q1 q2) (FI.sm hv (-2) (FI.add hv q3 q4))
  have r1 : FI n v (8 * n + 3) 8 _ _ :=
    FI.mu hv am2 (FI.add hv (FI.sm hv 16 F.lead) (FI.sm hv (-8) w)) (by ring)
  have r2 : FI n v (8 * n + 3) 8 _ _ :=
    FI.mu hv am (FI.add hv (FI.sm hv 16 D.lead) (FI.sm hv (-8) w2)) (by ring)
  have s1 : FI n v (7 * n + 4) 7 _ _ := FI.mu hv D.a H.m2 (by ring)
  have s2 : FI n v (7 * n + 4) 7 _ _ := FI.mu hv F.a H.m22 (by ring)
  have s3 : FI n v (8 * n + 4) 8 _ _ := FI.mu hv F.a (FI.add hv (FI.sm hv 2 s1) s2) (by ring)
  have y4 := FI.add hv (FI.uu hv (FI.add hv (FI.uu hv y40 (l' := 8 * n + 3) (by ring)) (FI.add hv r1 r2))
    (l' := 8 * n + 4) (by ring)) (FI.sm hv (-1) s3)
  have aa : FI n v (2 * n) 2 _ _ := FI.mu hv F.a F.a (by ring)
  have aa2 : FI n v (4 * n + 2) 4 _ _ := FI.mu hv F.a D.a (by ring)
  have ae : FI n v (4 * n + 1) 4 _ _ := FI.mu hv F.a e (by ring)
  have ae2 : FI n v (6 * n + 3) 6 _ _ := FI.add hv (FI.mu hv D.a e (by ring)) (FI.mu hv F.a e2 (by ring))
  have k3 : SI n v 3 _ _ := SI.mu hv F.c3 D.K
  have k1 : SI n v 1 _ _ := SI.mu hv F.c1 F.K
  have G1 : FI n v (2 * n) 9 _ fun t => vY1 n * (ex t * av n t ^ 2) :=
    (FI.scu hv (eY1_is hv F D H) (FI.mu hv F.E aa (zero_add _))).congr fun t _ => by ring
  have G2 : FI n v (4 * n + 2) 9 _ fun t => vA n * (2 * (ex t * av n t * avv n t)) :=
    (FI.scu hv (eA_is hv F D) (FI.mu hv F.E (FI.sm hv 2 aa2) (zero_add _))).congr fun t _ => by
      push_cast
      ring
  have G3 : FI n v (4 * n + 1) 9 _ fun t => vY2 n * xx n t :=
    (FI.scu hv (eY2_is hv F D) (FI.mu hv F.E (FI.sm hv 4 ae) (zero_add _))).congr fun t _ => by
      unfold xx
      push_cast
      ring
  have G4 : FI n v (6 * n + 3) 9 _ fun t => vB n * xxv n t :=
    (FI.scu hv (eB_is hv F) (FI.mu hv F.E (FI.sm hv 4 ae2) (zero_add _))).congr fun t _ => by
      unfold xxv
      push_cast
      ring
  have G5 : FI n v (6 * n + 2) 9 _ fun t => Real.cos (3 * (Real.pi * n)) * Kgv n * yy n t :=
    (FI.scu hv k3 (FI.mu hv F.E y3 (zero_add _))).congr fun t _ => by
      unfold yy
      push_cast
      ring
  have G6 : FI n v (8 * n + 4) 9 _ fun t => Real.cos (Real.pi * n) * Kg n * yyv n t :=
    (FI.scu hv k1 (FI.mu hv F.E y4 (zero_add _))).congr fun t _ => by
      unfold yyv
      push_cast
      ring
  have ca := (av_po h0 h1).1
  have ca' := (avv_po h0 h1).1
  have ce := ex_cont
  obtain ⟨i1, j1⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp G1 (by fun_prop) (by push_cast; ring) h_1
  obtain ⟨i2, j2⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp G2 (by fun_prop) (by push_cast; ring) h_2
  obtain ⟨i3, j3⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp G3 (continuous_const.mul (xx_po h0 h1).1)
    (by push_cast; ring) h_3
  obtain ⟨i4, j4⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp G4 (continuous_const.mul (xxv_po h0 h1).1)
    (by push_cast; ring) h_4
  obtain ⟨i5, j5⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp G5 (continuous_const.mul (yy_po h0 h1).1)
    (by push_cast; ring) h_5
  obtain ⟨i6, j6⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp G6 (continuous_const.mul (yyv_po h0 h1).1)
    (by push_cast; ring) h_6
  obtain ⟨i7, j7⟩ := FI.int (Q := 9 * (n + 1)) h0 hv hp H.t72 (tsv_po h0 h1).1 (by push_cast; ring) h_7
  refine ⟨_, (((j1.add j2).add (j3.add j4)).add ((j5.add j6).add j7)).congr fun s s0 => ?_,
    ((i1.add hv i2).add hv (i3.add hv i4)).add hv ((i5.add hv i6).add hv i7)⟩
  by_cases s1 : s ≤ 1
  · simp [s1]
  · simp only [s1, ite_false]
    unfold ht dsev
    ring

/-! ### The value -/

/-- If the number of the program is not zero, then the finite part of the integrand of D₇ is not zero. -/
theorem dseven_audible (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5, 6, 7, 8, 9] n) (F : FiveIs n v f) (D : DIs n v g) (c : CellE)
    (gt : (dSevenV f g p c).ne = true) : Audible (9 * (n + 1)) (dSevenDensity n) := by
  have g0 : (dSevenV f g p c).g = true := (Bool.and_eq_true_iff.1 gt).1
  have N := near9_is h0 h1 hv hp F D
  have H := nine_is h0 h1 hv hp F D N c
  obtain ⟨g1, g2⟩ := Sc.add_g g0
  obtain ⟨W, b, b'⟩ := dFar7_is h0 h1 hv hp F D H c g2
  obtain ⟨V, co, a, -, -, a'⟩ := Nm.Is.value h0 hv hp hR (dNear7_is h0 h1 hv F D N H) (ht_cont (dsev_cont h0 h1) n 9)
    (fun j i q => q.2) 6 9 (Q := 9 * (n + 1)) (by push_cast; ring) (by unfold jJ; push_cast; linarith)
    (no_word9 h0 h1 hF) (Nm.val_g g1)
  have v1 := a' false fun _ _ => false
  have sk : skipped n 6 9 (fun _ _ => false) co = 0 := by simp [skipped]
  rw [sk, sub_zero] at v1
  have m0 := mu4_pos n
  have all := (a.add b).congr (g := fun s => 1 / mu4 n ^ 9 * dSevenDensity n (5 / 4 * s)) fun s s0 => by
    rw [dsev_eq h0 h1 (by linarith)]
    unfold ht
    by_cases s1 : s ≤ 1
    · simp only [s1, ite_true]
      ring
    · simp only [s1, ite_false]
      ring
  have nz : V + W ≠ 0 := by
    have := (v1.add hv b').ne hv gt
    simpa [pf] using this
  have back := ((Fp.scale (T := 4 / 5) (by norm_num) all).smul (mu4 n ^ 9)).congr (g := dSevenDensity n)
    fun s s0 => by
      rw [show (5 / 4 : ℝ) * (4 / 5 * s) = s by ring]
      field_simp
  refine (audible_iff back).2 ?_
  have : (0 : ℝ) < (4 / 5) ^ (9 * (n + 1) - 3) := Real.rpow_pos_of_pos (by norm_num) _
  exact mul_ne_zero (pow_pos m0 9).ne' (mul_ne_zero this.ne' nz)

/-- One cell: D₇ ≠ 0 for |R n − N₀| ≤ W. -/
theorem dscell_ne (c : CellA) (E : List V4) (d : CellD) (e : CellE) (hR : 0 < c.p.R) (hW : 0 < c.p.W)
    (gt : (dSevenV (five c E) (dchain c.p (five c E) d) c.p e).ne = true) (h0 : 0 < n) (h1 : n < 1)
    (hF : Free [2, 3, 4, 5, 6, 7, 8, 9] n) (lo : ((c.p.N0 - c.p.W : ℤ) : ℝ) ≤ c.p.R * n)
    (hi : c.p.R * n ≤ ((c.p.N0 + c.p.W : ℤ) : ℝ)) : Audible (9 * (n + 1)) (dSevenDensity n) := by
  have W0 : (0 : ℝ) < c.p.W := by exact_mod_cast hW
  push_cast at lo hi
  obtain ⟨v, hx⟩ : ∃ v : ℝ, v = (c.p.R * n - c.p.N0) / c.p.W := ⟨_, rfl⟩
  have hv : |v| ≤ 1 := by
    rw [hx, abs_div, abs_of_pos W0, div_le_one W0, abs_le]
    constructor <;> linarith
  have hp : c.p.At n v := by
    show (c.p.R : ℝ) * n = c.p.N0 + c.p.W * _
    rw [hx]
    field_simp
    ring
  have fi := five_is h0 h1 hv c E hp hR
  exact dseven_audible h0 h1 hv hp hR hF fi (dchain_is h0 h1 hv hp fi d) e gt

end FHTZeros.TM
