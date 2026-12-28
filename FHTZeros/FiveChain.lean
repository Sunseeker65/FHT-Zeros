import FHTZeros.Hats
import FHTZeros.DFiveNumber

/-!
# The functions of the chain for C₅

`five_is`: every object that the program `five` builds stands for its function.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ}

/-- ∫₀^t e^(2y) y^n G δ, without the factor e^(−2t) of `lagg`. -/
noncomputable def lgg (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * pab n y

/-- `cThree` without its factor t^n. -/
noncomputable def cT (n t : ℝ) : ℝ := -8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) +
    4 * (av n t * av n t * (Bg n t * Bg n t))

theorem pab_form (n t : ℝ) : pab n t = t ^ n * (gg n t * del n t) := by
  unfold pab
  rw [av_form, Bg_form]
  linear_combination (t ^ n * gg n t * del n t) * ex_up t

theorem cT_form (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : cT n t = -8 * (gg n t * lgg n t +
    (intB n - lam n t) * del n t) + 4 * (gg n t * del n t * (gg n t * del n t)) := by
  unfold cT
  rw [lead_form h0 h1, av_form, Bg_form, show lagg n t = ex t * lgg n t from rfl]
  linear_combination (-8 * gg n t * lgg n t - 8 * (intB n - lam n t) * del n t +
    4 * (gg n t * del n t) ^ 2 * (ex t * up t + 1)) * ex_up t

theorem lam_cont (h0 : 0 < n) : Continuous (lam n) :=
  prim_cont ((ex_cont.mul (pn_cont h0)).mul ((gg_cont h0).mul (del_cont h0)))
theorem muu_cont (h0 : 0 < n) : Continuous (muu n) :=
  prim_cont ((up_cont.mul (pn_cont h0)).mul (gam_cont h0))
theorem lgg_cont (h0 : 0 < n) (h1 : n < 1) : Continuous (lgg n) :=
  prim_cont (up_cont.mul (pab_po h0 h1).1)
theorem cT_cont (h0 : 0 < n) (h1 : n < 1) : Continuous (cT n) := by
  have a := (av_po h0 h1).1
  have b := (b_po h0 h1).1
  have c := (lagg_po h0 h1).1
  have d := (lead_po h0 h1).1
  unfold cT
  exact ((continuous_const.mul (a.mul c)).add (continuous_const.mul (d.mul b))).add
    (continuous_const.mul ((a.mul a).mul (b.mul b)))

structure FiveIs (n v : ℝ) (f : Five) : Prop where
  up : NI n v 0 (fun _ m => m = 0) f.up up
  up' : NI n v 0 (Cl 0 0) f.up FHTZeros.up
  ex : NI n v 0 (Cl 0 0) f.ex FHTNum.ex
  gam : NI n v 1 (Cl 1 0) f.gam (gam n)
  del : NI n v 1 (Cl 1 0) f.del (del n)
  gg : NI n v 1 (Cl 0 0) f.gg (gg n)
  gd : NI n v 2 (Cl 1 0) f.gd fun t => FHTZeros.gg n t * FHTZeros.del n t
  lam : NI n v 3 (Cl 2 0) f.lam (lam n)
  hh : NI n v 3 (Cl 0 0) f.hh fun t => intB n - FHTZeros.lam n t
  lg : NI n v 3 (Cl 2 0) f.lg (lgg n)
  cc : NI n v 4 (Cl 1 0) f.c3 (cT n)
  mu : NI n v 2 (Cl 2 0) f.mu (muu n)
  nu : NI n v 5 (Cl 2 0) f.nu (nuu n)
  K : SI n v 1 f.K (Kg n)
  I : SI n v 3 f.I (intB n)
  I3 : SI n v 5 f.I3 (-dFive n)
  E : FI n v 0 0 f.E FHTNum.ex
  a : FI n v n 1 f.a (av n)
  b : FI n v n 1 f.b (Bg n)
  ab : FI n v (2 * n) 2 f.ab fun t => av n t * Bg n t
  lead : FI n v (3 * n) 3 f.lead (lead n)
  lagg : FI n v (3 * n) 3 f.lagg (lagg n)
  mid : FI n v (2 * n + 1) 2 f.mid (mid n)
  tl : FI n v (5 * n) 5 f.tl (tl n)
  c1 : SI n v 0 f.c1 (Real.cos (Real.pi * n))
  c2 : SI n v 0 f.c2 (Real.cos (2 * (Real.pi * n)))
  c3 : SI n v 0 f.c3' (Real.cos (3 * (Real.pi * n)))

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Fm.tl Fm.lg Fm.pr Fm.mul Fm.add Fm.sm
  Fm.at1 Fm.one Sc.mul Sc.add Sc.sm Sc.dbl Pl.co

theorem five_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) (c : CellA) (E : List V4) (hp : c.p.At n v)
    (hR : 0 < c.p.R) : FiveIs n v (five c E) := by
  have up0 : NI n v 0 (fun _ m => m = 0) (Nm.exp 1) up :=
    (Nm.is_exp (S := fun _ m => m = 0) hv h0 (sg := 1) (by simp) fun j => rfl).congr fun s _ _ => by
      unfold ht up
      rw [pow_zero, div_one]
      congr 1
      push_cast
      ring
  have up' : NI n v 0 (Cl 0 0) (Nm.exp 1) up := up0.mono fun _ _ q => ⟨Nat.zero_le _, by rw [q]; exact Nat.zero_le _⟩
  have ex' : NI n v 0 (Cl 0 0) (Nm.exp (-1)) ex :=
    (Nm.is_exp hv h0 (sg := -1) (by simp) fun j => ⟨le_rfl, Nat.zero_le _⟩).congr fun s _ _ => by
      unfold ht ex
      rw [pow_zero, div_one]
      congr 1
      push_cast
      ring
  have e1 := ex'.at1 hv
  have Ef := FI.expF hv hp (A := E) e1
  have gam' : NI n v 1 (Cl 1 0) (five c E).gam (gam n) :=
    NI.pr h0 hv hp ex' ex_cont (fun t => rfl) fun y => mul_comm _ _
  have a' : FI n v n 1 (five c E).a (av n) :=
    (FI.tl hv hp (FI.one hv) (by push_cast; ring) (fun t _ => (av_deriv h0 t).congr_deriv (by ring))
      (av_po h0 h1)).pw (zero_add n)
  have K' : SI n v 1 (five c E).K (Kg n) :=
    (((e1.mul hv a'.at1).congr rfl).add hv (gam'.at1 hv)).congr (by
      rw [av_form]
      unfold gg
      linear_combination (Kg n - gam n (5 / 4)) * ex_up (5 / 4))
  have gg' : NI n v 1 (Cl 0 0) (five c E).gg (gg n) :=
    (NI.add hv (NI.cst hv K') (NI.sm hv (-1) (gam'.low (Nat.zero_le _)))).congr fun t _ => by
      unfold gg
      push_cast
      ring
  have del' : NI n v 1 (Cl 1 0) (five c E).del (del n) :=
    NI.pr h0 hv hp up' up_cont (fun t => rfl) fun y => mul_comm _ _
  have b' : FI n v n 1 (five c E).b (Bg n) :=
    (FI.lg hv hp (FI.one hv) (by push_cast; ring) (by linarith)
      (show SI n v 1 _ (Bg n (5 / 4)) from SI.mul hv e1 (del'.at1 hv))
      (fun t _ => (b_deriv h0 t).congr_deriv (by ring))).pw (zero_add n)
  have gd' : NI n v 2 (Cl 1 0) (five c E).gd fun t => gg n t * del n t := NI.mul h0 hv gg' del'
  have gdc := (gg_cont h0).mul (del_cont h0)
  have lam' : NI n v 3 (Cl 2 0) (five c E).lam (lam n) :=
    NI.pr h0 hv hp (NI.mul h0 hv ex' gd') (ex_cont.mul gdc) (fun t => rfl) fun y => by ring
  have ab' : FI n v (2 * n) 2 (five c E).ab fun t => av n t * Bg n t := (FI.mul hv a' b').pw (by ring)
  have lead' : FI n v (3 * n) 3 (five c E).lead (lead n) :=
    (FI.tl hv hp ab' (by push_cast; ring) (fun t _ => (lead_der h0 h1 t).congr_deriv (by unfold pab; ring))
      (lead_po h0 h1)).pw (by ring)
  have I' : SI n v 3 (five c E).I (intB n) :=
    (((e1.mul hv lead'.at1).congr rfl).add hv (lam'.at1 hv)).congr (by
      rw [lead_form h0 h1]
      linear_combination (intB n - lam n (5 / 4)) * ex_up (5 / 4))
  have hh' : NI n v 3 (Cl 0 0) (five c E).hh fun t => intB n - lam n t :=
    (NI.add hv (NI.cst hv I') (NI.sm hv (-1) (lam'.low (Nat.zero_le _)))).congr fun t _ => by
      push_cast
      ring
  have lg' : NI n v 3 (Cl 2 0) (five c E).lg (lgg n) :=
    NI.pr h0 hv hp (NI.mul h0 hv up' gd') (up_cont.mul gdc) (fun t => rfl) fun y => by
      show Real.exp (2 * y) * pab n y = y ^ n * (Real.exp (2 * y) * (gg n y * del n y))
      rw [pab_form]
      ring
  have lagg' : FI n v (3 * n) 3 (five c E).lagg (lagg n) :=
    (FI.lg hv hp ab' (by push_cast; ring) (by linarith)
      (show SI n v 3 _ (lagg n (5 / 4)) from SI.mul hv e1 (lg'.at1 hv))
      (fun t _ => (lagg_der h0 h1 t).congr_deriv (by unfold pab; ring))).pw (by ring)
  have mu' : NI n v 2 (Cl 2 0) (five c E).mu (muu n) :=
    NI.pr h0 hv hp (NI.mul h0 hv up' gam') (up_cont.mul (gam_cont h0)) (fun t => rfl) fun y => by ring
  have mid' : FI n v (2 * n + 1) 2 (five c E).mid (mid n) :=
    (FI.pr hv h0 hp a' (by push_cast; ring) ((SI.add hv (K'.mul hv (del'.at1 hv))
      (SI.sm hv (-1) (mu'.at1 hv))).congr (by
        rw [mid_form h0]
        push_cast
        ring)) fun t _ => mid_deriv h0 h1 t).pw (by ring)
  have c3' : NI n v 4 (Cl 1 0) (five c E).c3 (cT n) :=
    (NI.add hv (NI.sm hv (-8) (NI.add hv ((NI.mul h0 hv gg' lg').low (c := 1) (by norm_num))
      (NI.mul h0 hv hh' del'))) (NI.sm hv 4 ((NI.mul h0 hv gd' gd').low (c := 1) (by norm_num)))).congr
        fun t _ => by
      rw [cT_form h0 h1]
      push_cast
      ring
  have tl' : FI n v (5 * n) 5 (five c E).tl (tl n) := by
    have g : FI n v (4 * n) 4 _ (cT n) :=
      (FI.add hv (FI.sm hv (-8) (FI.add hv ((FI.mul hv a' lagg').pw (l' := 4 * n) (by ring))
        ((FI.mul hv lead' b').pw (by ring)))) (FI.sm hv 4 ((FI.mul hv ab' ab').pw (by ring)))).congr
          fun t _ => by
        unfold cT
        push_cast
        ring
    exact (FI.tl hv hp g (by push_cast; ring) (fun t _ => lead_deriv (cThree_po h0 h1).1 _ t)
      (tl_po h0 h1)).pw (by ring)
  have nu' : NI n v 5 (Cl 2 0) (five c E).nu (nuu n) :=
    NI.pr h0 hv hp (NI.mul h0 hv ex' c3') (ex_cont.mul (cT_cont h0 h1)) (fun t => rfl) fun y => by
      show ex y * (y ^ n * cT n y) = y ^ n * (ex y * cT n y)
      ring
  have I3' : SI n v 5 (five c E).I3 (-dFive n) :=
    (((e1.mul hv tl'.at1).congr rfl).add hv (nu'.at1 hv)).congr (by
      rw [tl_form]
      linear_combination (-dFive n - nuu n (5 / 4)) * ex_up (5 / 4))
  have c1' : (five c E).c1.Is v (Real.cos (Real.pi * n)) := co_is hv hp hR h0 h1
  have c2' : (five c E).c2.Is v (Real.cos (2 * (Real.pi * n))) := c1'.dbl hv
  have cc : (five c E).c3'.Is v (Real.cos (3 * (Real.pi * n))) :=
    (((c2'.mul hv c1').sm hv 2).add hv (c1'.sm hv (-1))).congr (by
      have := cos_three (Real.pi * n)
      push_cast
      linarith)
  exact ⟨up0, up', ex', gam', del', gg', gd', lam', hh', lg', c3', mu', nu', K', I', I3', Ef, a', b', ab', lead', lagg',
    mid', tl', SI.of c1', SI.of c2',
    SI.of cc⟩

end FHTZeros.TM
