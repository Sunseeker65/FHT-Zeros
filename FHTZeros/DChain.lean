import FHTZeros.FiveChain
import FHTZeros.DProgram

/-!
# The variation of the chain

`dchain_is`: every object that the program `dchain` builds stands for its function.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ}

/-! ### The functions -/

noncomputable def ggv (n t : ℝ) : ℝ := Kgv n - ∫ y in (0 : ℝ)..t, ex y * qn n y
noncomputable def delv (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * qn n y
noncomputable def gdv (n t : ℝ) : ℝ := ggv n t * del n t + gg n t * delv n t
noncomputable def lamv (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * pabv n y
noncomputable def lggv (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * pabv n y
noncomputable def hhv (n t : ℝ) : ℝ := intBv n - lamv n t
noncomputable def cTv (n t : ℝ) : ℝ := -8 * (avv n t * lagg n t + av n t * laggv n t) +
    -8 * (leadv n t * Bg n t + lead n t * Bgv n t) +
    8 * (av n t * avv n t * Bg n t ^ 2 + av n t ^ 2 * Bg n t * Bgv n t)
noncomputable def nuuv (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * cThreev n y
noncomputable def dJ (n : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), ex y * cThreev n y

theorem avv_form (n t : ℝ) : avv n t = up t * ggv n t := rfl
theorem Bgv_form (n t : ℝ) : Bgv n t = ex t * delv n t := rfl
theorem leadv_form (n t : ℝ) : leadv n t = up t * hhv n t := rfl
theorem laggv_form (n t : ℝ) : laggv n t = ex t * lggv n t := rfl
theorem tlv_form (n t : ℝ) : tlv n t = up t * (dJ n - nuuv n t) := rfl

theorem qn_form (h0 : 0 < n) {t : ℝ} (ht : 0 ≤ t) : qn n t = t ^ 2 * (t ^ n) ^ 3 := by
  unfold qn
  rw [Real.rpow_add_of_nonneg ht (by linarith) (by norm_num), mul_comm (3 : ℝ) n, Real.rpow_mul ht]
  have e1 : (t ^ n) ^ (3 : ℝ) = (t ^ n) ^ 3 := by
    rw [← Real.rpow_natCast]
    norm_num
  have e2 : t ^ (2 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e1, e2]
  ring

theorem qn_split (h0 : 0 < n) {t : ℝ} (ht : 0 ≤ t) : qn n t = t ^ n * t ^ (2 * n + 2) := by
  unfold qn
  rw [← Real.rpow_add_of_nonneg ht h0.le (by linarith)]
  congr 1
  ring

theorem pabv_near (n t : ℝ) : pabv n t = qn n t * (gg n t * del n t) + t ^ n * gdv n t := by
  unfold pabv gdv
  rw [av_form, Bg_form, avv_form, Bgv_form]
  linear_combination (qn n t * gg n t * del n t + t ^ n * ggv n t * del n t + t ^ n * gg n t * delv n t) * ex_up t

theorem cTv_near (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : cTv n t = -8 * ((ggv n t * lgg n t + gg n t * lggv n t) +
    (hhv n t * del n t + (intB n - lam n t) * delv n t)) + 8 * (gg n t * del n t * gdv n t) := by
  unfold cTv gdv
  rw [lead_form h0 h1, av_form, Bg_form, avv_form, Bgv_form, leadv_form, laggv_form,
    show lagg n t = ex t * lgg n t from rfl]
  linear_combination (-8 * (ggv n t * lgg n t + gg n t * lggv n t) -
    8 * (hhv n t * del n t + (intB n - lam n t) * delv n t) +
    8 * (gg n t * del n t * (ggv n t * del n t + gg n t * delv n t)) * (ex t * up t + 1)) * ex_up t

theorem cThreev_split (n t : ℝ) : cThreev n t = qn n t * cT n t + t ^ n * cTv n t := by
  unfold cThreev cT cTv
  ring

section
variable (h0 : 0 < n) (h1 : n < 1)
include h0 h1
theorem qn_cont : Continuous (qn n) := (qn_po h0 h1).1
theorem ggv_cont : Continuous (ggv n) := continuous_const.sub (prim_cont (ex_cont.mul (qn_cont h0 h1)))
theorem delv_cont : Continuous (delv n) := prim_cont (up_cont.mul (qn_cont h0 h1))
theorem gdv_cont : Continuous (gdv n) :=
  ((ggv_cont h0 h1).mul (del_cont h0)).add ((gg_cont h0).mul (delv_cont h0 h1))
theorem lamv_cont : Continuous (lamv n) := prim_cont (ex_cont.mul (pabv_po h0 h1).1)
theorem lggv_cont : Continuous (lggv n) := prim_cont (up_cont.mul (pabv_po h0 h1).1)
theorem cTv_cont : Continuous (cTv n) := by
  have a := (av_po h0 h1).1
  have b := (b_po h0 h1).1
  have c := (lagg_po h0 h1).1
  have d := (lead_po h0 h1).1
  have a' := (avv_po h0 h1).1
  have b' := (Bgv_po h0 h1).1
  have c' := (laggv_po h0 h1).1
  have d' := (leadv_po h0 h1).1
  unfold cTv
  exact ((continuous_const.mul ((a'.mul c).add (a.mul c'))).add
    (continuous_const.mul ((d'.mul b).add (d.mul b')))).add
    (continuous_const.mul (((a.mul a').mul (b.pow 2)).add (((a.pow 2).mul b).mul b')))
end

/-! ### The objects of the program -/

/-- Near the bang, words with m ≤ j. -/
abbrev NZ (n v : ℝ) (k : ℕ) (m : Nm) (f : ℝ → ℝ) : Prop := NI n v k (Cl 0 0) m f

theorem NZ.mul (hn : 0 < n) (hv : |v| ≤ 1) {k k' m : ℕ} {x y : Nm} {f g : ℝ → ℝ} (hx : NZ n v k x f)
    (hy : NZ n v k' y g) (e : k + k' = m := by rfl) : NZ n v m (x.mul y) fun t => f t * g t := by
  have := NI.mul hn hv hx hy
  rwa [e] at this

theorem NZ.prs (hn : 0 < n) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {k : ℕ} {x y : Nm} {f g F G : ℝ → ℝ}
    (hx : NZ n v (k + 2) x g) (hy : NZ n v k y f) (cf : Continuous f) (cg : Continuous g) (cF : Continuous F)
    (hG : ∀ t, G t = ∫ y in (0 : ℝ)..t, F y)
    (hF : ∀ y, 0 ≤ y → F y = y ^ 2 * (y ^ n) ^ 3 * f y + y ^ n * g y) :
    NZ n v (k + 3) ((y.pr p 3).add (x.pr p 1)) G := by
  have p0 : Continuous fun y : ℝ => y ^ n := pn_cont hn
  have c1 : Continuous fun y : ℝ => y ^ 2 * (y ^ n) ^ 3 * f y := ((continuous_id.pow 2).mul (p0.pow 3)).mul cf
  have c2 : Continuous fun y : ℝ => y ^ n * g y := p0.mul cg
  have a := (NI.pr3 hn hv hp hy cf (fun t => rfl) fun y _ => rfl).low (Nat.zero_le _)
  have b := (NI.pr hn hv hp hx cg (fun t => rfl) fun y => rfl).low (Nat.zero_le _)
  refine (NI.add hv a b).congr fun t t0 => ?_
  rw [hG, ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le t0] at hy
  exact (hF y hy.1).symm

structure DIs (n v : ℝ) (g : DChain) : Prop where
  gg : NZ n v 3 g.gg (ggv n)
  del : NZ n v 3 g.del (delv n)
  hh : NZ n v 5 g.hh (hhv n)
  mid1 : NZ n v 2 g.mid1 (FHTNum.mid n)
  mid2 : NZ n v 4 g.mid2 (midv n)
  nu : NZ n v 7 g.nu (nuuv n)
  K : SI n v 3 g.K (Kgv n)
  I : SI n v 5 g.I (intBv n)
  I3 : SI n v 7 g.I3 (dJ n)
  a : FI n v (3 * n + 2) 3 g.a (avv n)
  b : FI n v (3 * n + 2) 3 g.b (Bgv n)
  lead : FI n v (5 * n + 2) 5 g.lead (leadv n)
  mid : FI n v (4 * n + 3) 4 g.mid (midv n)
  lagg : FI n v (5 * n + 2) 5 g.lagg (laggv n)
  tl : FI n v (7 * n + 2) 7 g.tl (tlv n)
  c4 : SI n v 0 g.c4 (Real.cos (4 * (Real.pi * n)))
  c5 : SI n v 0 g.c5 (Real.cos (5 * (Real.pi * n)))

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Fm.tl Fm.lg Fm.pr Fm.mul Fm.add Fm.sm
  Fm.at1 Fm.one Sc.mul Sc.add Sc.sm Sc.dbl Pl.co

theorem cos_five (x : ℝ) : Real.cos (5 * x) = 2 * (Real.cos (4 * x) * Real.cos x) + -1 * Real.cos (3 * x) := by
  have a := Real.cos_add (4 * x) x
  have b := Real.cos_sub (4 * x) x
  rw [show 4 * x + x = 5 * x by ring] at a
  rw [show 4 * x - x = 3 * x by ring] at b
  linarith

theorem dchain_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {f : Five} (h : FiveIs n v f)
    (c : CellD) : DIs n v (dchain p f c) := by
  have e1 := h.ex.at1 hv
  have gc := (gg_cont h0).mul (del_cont h0)
  have gdc := gdv_cont h0 h1
  have de := h.del.low (Nat.zero_le 1)
  have gde := h.gd.low (Nat.zero_le 1)
  have lge := h.lg.low (Nat.zero_le 2)
  have cce := h.cc.low (Nat.zero_le 1)
  have one' : FI n v (2 * n + 2) 2 Fm.one fun t => t ^ (2 * n + 2) * 1 := (FI.one hv).shift.pw (zero_add _)
  have gam' : NZ n v 3 (f.ex.pr p 3) fun t => ∫ y in (0 : ℝ)..t, ex y * qn n y :=
    (NI.pr3 h0 hv hp h.ex ex_cont (fun t => rfl) fun y y0 => by rw [qn_form h0 y0]; ring).low (Nat.zero_le _)
  have a' : FI n v (3 * n + 2) 3 (dchain p f c).a (avv n) :=
    (FI.tl hv hp one' (by push_cast; ring) (fun t t0 => (Tl_der (qn_po h0 h1) t).congr_deriv (by
      rw [qn_split h0 t0, mul_one])) (avv_po h0 h1)).pw (by ring)
  have K' : SI n v 3 (dchain p f c).K (Kgv n) :=
    (((e1.mul hv a'.at1).congr rfl).add hv (gam'.at1 hv)).congr (by
      rw [avv_form]
      unfold ggv
      linear_combination (Kgv n - ∫ y in (0 : ℝ)..(5 / 4), ex y * qn n y) * ex_up (5 / 4))
  have gg' : NZ n v 3 (dchain p f c).gg (ggv n) :=
    (NI.add hv (NI.cst hv K') (NI.sm hv (-1) gam')).congr fun t _ => by
      unfold ggv
      push_cast
      ring
  have del' : NZ n v 3 (dchain p f c).del (delv n) :=
    (NI.pr3 h0 hv hp h.up' up_cont (fun t => rfl) fun y y0 => by
      rw [qn_form h0 y0]
      show Real.exp (2 * y) * _ = _ * Real.exp (2 * y)
      ring).low (Nat.zero_le _)
  have b' : FI n v (3 * n + 2) 3 (dchain p f c).b (Bgv n) :=
    (FI.lg hv hp one' (by push_cast; ring) (by linarith)
      (show SI n v 3 _ (Bgv n (5 / 4)) from SI.mul hv e1 (del'.at1 hv))
      (fun t t0 => (Lg_der (qn_po h0 h1) t).congr_deriv (by
        rw [qn_split h0 t0, mul_one]
        rfl))).pw (by ring)
  have gd1 : NZ n v 4 _ fun t => ggv n t * FHTZeros.del n t := NZ.mul h0 hv gg' de
  have gd2 : NZ n v 4 _ fun t => FHTZeros.gg n t * delv n t := NZ.mul h0 hv h.gg del'
  have gd' : NZ n v 4 _ (gdv n) := NI.add hv gd1 gd2
  have eg1 : NZ n v 4 _ fun t => ex t * gdv n t := NZ.mul h0 hv h.ex gd'
  have eg2 : NZ n v 2 _ fun t => ex t * (FHTZeros.gg n t * FHTZeros.del n t) := NZ.mul h0 hv h.ex gde
  have lam' : NZ n v 5 _ (lamv n) := NZ.prs (F := fun y => ex y * pabv n y) h0 hv hp eg1 eg2 (ex_cont.mul gc) (ex_cont.mul gdc) (ex_cont.mul (pabv_po h0 h1).1) (fun t => rfl)
    fun y y0 => by
      rw [pabv_near, qn_form h0 y0]
      ring
  have s1 : FI n v (4 * n + 2) 4 _ fun t => avv n t * Bg n t := (FI.mul hv a' h.b).pw (by ring)
  have s2 : FI n v (4 * n + 2) 4 _ fun t => av n t * Bgv n t := (FI.mul hv h.a b').pw (by ring)
  have ab' : FI n v (4 * n + 2) 4 _ fun t => avv n t * Bg n t + av n t * Bgv n t :=
    FI.add hv s1 s2
  have pab' : FI n v (4 * n + 2) 4 _ fun t => t ^ (2 * n + 2) * (av n t * Bg n t) +
      (avv n t * Bg n t + av n t * Bgv n t) := FI.add hv (h.ab.shift.pw (by ring)) ab'
  have pabe : ∀ t : ℝ, 0 ≤ t → pabv n t = t ^ n * (t ^ (2 * n + 2) * (av n t * Bg n t) +
      (avv n t * Bg n t + av n t * Bgv n t)) := fun t t0 => by
    unfold pabv
    rw [qn_split h0 t0]
    ring
  have lead' : FI n v (5 * n + 2) 5 (dchain p f c).lead (leadv n) :=
    (FI.tl hv hp pab' (by push_cast; ring) (fun t t0 => (Tl_der (pabv_po h0 h1) t).congr_deriv (by
      rw [pabe t t0])) (leadv_po h0 h1)).pw (by ring)
  have I' : SI n v 5 (dchain p f c).I (intBv n) :=
    (((e1.mul hv lead'.at1).congr rfl).add hv (lam'.at1 hv)).congr (by
      rw [leadv_form]
      unfold hhv
      linear_combination (intBv n - lamv n (5 / 4)) * ex_up (5 / 4))
  have hh' : NZ n v 5 (dchain p f c).hh (hhv n) :=
    (NI.add hv (NI.cst hv I') (NI.sm hv (-1) lam')).congr fun t _ => by
      unfold hhv
      push_cast
      ring
  have ug1 : NZ n v 4 _ fun t => FHTZeros.up t * gdv n t := NZ.mul h0 hv h.up' gd'
  have ug2 : NZ n v 2 _ fun t => FHTZeros.up t * (FHTZeros.gg n t * FHTZeros.del n t) := NZ.mul h0 hv h.up' gde
  have lg' : NZ n v 5 _ (lggv n) := NZ.prs (F := fun y => Real.exp (2 * y) * pabv n y) h0 hv hp ug1 ug2 (up_cont.mul gc) (up_cont.mul gdc)
    (up_cont.mul (pabv_po h0 h1).1) (fun t => rfl) fun y y0 => by
      rw [pabv_near, qn_form h0 y0]
      show Real.exp (2 * y) * _ = _ * (Real.exp (2 * y) * _) + _ * (Real.exp (2 * y) * _)
      ring
  have lagg' : FI n v (5 * n + 2) 5 (dchain p f c).lagg (laggv n) :=
    (FI.lg hv hp pab' (by push_cast; ring) (by linarith)
      (show SI n v 5 _ (laggv n (5 / 4)) from SI.mul hv e1 (lg'.at1 hv))
      (fun t t0 => (Lg_der (pabv_po h0 h1) t).congr_deriv (by
        rw [pabe t t0]
        rfl))).pw (by ring)
  have an : NZ n v 1 _ fun t => FHTZeros.up t * FHTZeros.gg n t := NZ.mul h0 hv h.up' h.gg
  have anc : Continuous fun t => FHTZeros.up t * FHTZeros.gg n t := up_cont.mul (gg_cont h0)
  have mid1' : NZ n v 2 (dchain p f c).mid1 (FHTNum.mid n) :=
    (NI.pr h0 hv hp an anc (fun t => rfl) fun y => rfl).low (Nat.zero_le _)
  have mid2' : NZ n v 4 (dchain p f c).mid2 (midv n) := by
    have a : NZ n v 4 _ _ := (NI.pr h0 hv hp (NZ.mul h0 hv h.up' gg') (up_cont.mul (ggv_cont h0 h1)) (fun t => rfl)
      fun y => rfl).low (Nat.zero_le _)
    have b : NZ n v 4 _ _ := (NI.pr3 h0 hv hp an anc (fun t => rfl) fun y _ => rfl).low (Nat.zero_le _)
    refine (NI.add hv a b).congr fun t t0 => ?_
    have p0 : Continuous fun y : ℝ => y ^ n := pn_cont h0
    have c1 : Continuous fun y : ℝ => y ^ 2 * (y ^ n) ^ 3 * (FHTZeros.up y * FHTZeros.gg n y) :=
      ((continuous_id.pow 2).mul (p0.pow 3)).mul anc
    have c2 : Continuous fun y : ℝ => y ^ n * (FHTZeros.up y * ggv n y) := p0.mul (up_cont.mul (ggv_cont h0 h1))
    unfold midv
    rw [← intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le t0] at hy
    show _ = y ^ n * avv n y + qn n y * av n y
    rw [qn_form h0 hy.1]
    rfl
  have mid' : FI n v (4 * n + 3) 4 (dchain p f c).mid (midv n) :=
    (FI.pr hv h0 hp (FI.add hv a' (h.a.shift.pw (by ring))) (by push_cast; ring) (mid2'.at1 hv)
      fun t t0 => (midv_der h0 h1 t).congr_deriv (by
        unfold pav
        rw [qn_split h0 t0]
        ring)).pw (by ring)
  have t1 : NZ n v 6 _ fun t => ggv n t * lgg n t := NZ.mul h0 hv gg' lge
  have t2 : NZ n v 6 _ fun t => FHTZeros.gg n t * lggv n t := NZ.mul h0 hv h.gg lg'
  have t3 : NZ n v 6 _ fun t => hhv n t * FHTZeros.del n t := NZ.mul h0 hv hh' de
  have t4 : NZ n v 6 _ fun t => (intB n - FHTZeros.lam n t) * delv n t := NZ.mul h0 hv h.hh del'
  have t5 : NZ n v 6 _ fun t => FHTZeros.gg n t * FHTZeros.del n t * gdv n t := NZ.mul h0 hv gde gd'
  have c3' : NZ n v 6 _ (cTv n) :=
    (NI.add hv (NI.sm hv (-8) (NI.add hv (NI.add hv t1 t2) (NI.add hv t3 t4))) (NI.sm hv 8 t5)).congr
        fun t _ => by
      rw [cTv_near h0 h1]
      push_cast
      ring
  have tl' : FI n v (7 * n + 2) 7 (dchain p f c).tl (tlv n) := by
    have w1 : FI n v (4 * n) 4 _ fun t => av n t * lagg n t := (FI.mul hv h.a h.lagg).pw (by ring)
    have w2 : FI n v (4 * n) 4 _ fun t => lead n t * Bg n t := (FI.mul hv h.lead h.b).pw (by ring)
    have w3 : FI n v (4 * n) 4 _ fun t => av n t * Bg n t * (av n t * Bg n t) := (FI.mul hv h.ab h.ab).pw (by ring)
    have g : FI n v (4 * n) 4 _ (cT n) :=
      (FI.add hv (FI.sm hv (-8) (FI.add hv w1 w2)) (FI.sm hv 4 w3)).congr
          fun t _ => by
        unfold cT
        push_cast
        ring
    have z1 : FI n v (6 * n + 2) 6 _ fun t => avv n t * lagg n t := (FI.mul hv a' h.lagg).pw (by ring)
    have z2 : FI n v (6 * n + 2) 6 _ fun t => av n t * laggv n t := (FI.mul hv h.a lagg').pw (by ring)
    have z3 : FI n v (6 * n + 2) 6 _ fun t => leadv n t * Bg n t := (FI.mul hv lead' h.b).pw (by ring)
    have z4 : FI n v (6 * n + 2) 6 _ fun t => lead n t * Bgv n t := (FI.mul hv h.lead b').pw (by ring)
    have z5 : FI n v (6 * n + 2) 6 _ fun t => av n t * Bg n t * (avv n t * Bg n t + av n t * Bgv n t) :=
      (FI.mul hv h.ab ab').pw (by ring)
    have g' : FI n v (6 * n + 2) 6 _ (cTv n) :=
      (FI.add hv (FI.sm hv (-8) (FI.add hv (FI.add hv z1 z2) (FI.add hv z3 z4))) (FI.sm hv 8 z5)).congr fun t _ => by
        unfold cTv
        push_cast
        ring
    exact (FI.tl hv hp (FI.add hv (g.shift.pw (by ring)) g') (by push_cast; ring)
      (fun t t0 => (Tl_der (cThreev_po h0 h1) t).congr_deriv (by
        rw [cThreev_split, qn_split h0 t0]
        show 2 * tlv n t - _ = 2 * tlv n t - _
        ring)) (tlv_po h0 h1)).pw (by ring)
  have ec1 : NZ n v 6 _ fun t => ex t * cTv n t := NZ.mul h0 hv h.ex c3'
  have ec2 : NZ n v 4 _ fun t => ex t * cT n t := NZ.mul h0 hv h.ex cce
  have nu' : NZ n v 7 (dchain p f c).nu (nuuv n) := NZ.prs (F := fun y => ex y * cThreev n y) h0 hv hp
    ec1 ec2 (ex_cont.mul (cT_cont h0 h1)) (ex_cont.mul (cTv_cont h0 h1))
    (ex_cont.mul (cThreev_po h0 h1).1) (fun t => rfl) fun y y0 => by
      rw [cThreev_split, qn_form h0 y0]
      ring
  have I3' : SI n v 7 (dchain p f c).I3 (dJ n) :=
    (((e1.mul hv tl'.at1).congr rfl).add hv (nu'.at1 hv)).congr (by
      rw [tlv_form]
      linear_combination (dJ n - nuuv n (5 / 4)) * ex_up (5 / 4))
  have c2 : f.c2.Is v (Real.cos (2 * (Real.pi * n))) := Sc.Is.congr h.c2 (by rw [pow_zero, div_one])
  have c4' : SI n v 0 (dchain p f c).c4 (Real.cos (4 * (Real.pi * n))) :=
    SI.of ((c2.dbl hv).congr (by congr 1; ring))
  have c5' : SI n v 0 (dchain p f c).c5 (Real.cos (5 * (Real.pi * n))) :=
    (SI.add hv (SI.sm hv 2 (SI.mul hv c4' h.c1)) (SI.sm hv (-1) h.c3)).congr (by
      rw [cos_five]
      push_cast
      ring)
  exact ⟨gg', del', hh', mid1', mid2', nu', K', I', I3', a', b', lead', mid', lagg', tl', c4', c5'⟩

end FHTZeros.TM
