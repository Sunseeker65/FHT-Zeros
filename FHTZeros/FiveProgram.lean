import FHTZeros.Program

/-!
# The program for C₅

`Cell` holds the interval and approximate Chebyshev coefficients of the functions far out. They need
no proof: `resid` measures how well they solve their equations.
-/

namespace FHTZeros.TM

structure CellA where
  p : Pl
  a : List V4
  b : List V4
  lead : List V4
  lagg : List V4
  mid : List V4
  tl : List V4

/-- e^(−3s/2) for s ≥ 1; e1 is its value at 1. -/
def expF (p : Pl) (E : List V4) (e1 : Sc) : Fm := Fm.lg p 0 0 E ⟨Row.zero, true⟩ e1

/-- The functions of the chain, at the bang and far out. -/
structure Five where
  up : Nm
  ex : Nm
  gam : Nm
  del : Nm
  gg : Nm
  gd : Nm
  lam : Nm
  hh : Nm
  mu : Nm
  lg : Nm
  c3 : Nm
  nu : Nm
  K : Sc
  I : Sc
  I3 : Sc
  E : Fm
  a : Fm
  b : Fm
  ab : Fm
  lead : Fm
  lagg : Fm
  mid : Fm
  tl : Fm
  c1 : Sc
  c2 : Sc
  c3' : Sc

def five (c : CellA) (E : List V4) : Five :=
  let p := c.p
  let up := Nm.exp 1
  let ex := Nm.exp (-1)
  let e1 := ex.at1
  let Ef := expF p E e1
  let a := Fm.tl p 1 0 c.a Fm.one
  let gam := ex.pr p 1
  let K := (e1.mul a.at1).add gam.at1
  let gg := (Nm.cst K).add (gam.sm (-1))
  let del := up.pr p 1
  let b := Fm.lg p 1 0 c.b Fm.one (e1.mul del.at1)
  let gd := gg.mul del
  let lam := (ex.mul gd).pr p 1
  let ab := a.mul b
  let lead := Fm.tl p 3 0 c.lead ab
  let I := (e1.mul lead.at1).add lam.at1
  let hh := (Nm.cst I).add (lam.sm (-1))
  let lg := (up.mul gd).pr p 1
  let lagg := Fm.lg p 3 0 c.lagg ab (e1.mul lg.at1)
  let mu := (up.mul gam).pr p 1
  let mid := Fm.pr p 2 1 c.mid a ((K.mul del.at1).add (mu.at1.sm (-1)))
  let c3 := (((gg.mul lg).add (hh.mul del)).sm (-8)).add ((gd.mul gd).sm 4)
  let c3f := (((a.mul lagg).add (lead.mul b)).sm (-8)).add ((ab.mul ab).sm 4)
  let tl := Fm.tl p 5 0 c.tl c3f
  let nu := (ex.mul c3).pr p 1
  let I3 := (e1.mul tl.at1).add nu.at1
  let c1 := p.co
  let c2 := c1.dbl
  let c3' := ((c2.mul c1).sm 2).add (c1.sm (-1))
  ⟨up, ex, gam, del, gg, gd, lam, hh, mu, lg, c3, nu, K, I, I3, Ef, a, b, ab, lead, lagg, mid, tl, c1, c2, c3'⟩

structure CellC where
  h2 : List V4
  h4 : List V4
  h5 : List V4
  h0 : List V4
  pole : Bool
  /-- the exponent j of the word that meets cos 2πn = 0, or 0 -/
  q : ℕ

/-- cos 2πn / (j − 2 − 4n) near n = 1/4 (j = 3) and n = 3/4 (j = 5). -/
def Pl.quart (p : Pl) (j : ℕ) : Sc :=
  let d := (4 * p.N0 - ((j : ℤ) - 2) * p.R).natAbs + 4 * p.W.natAbs
  let k : ℤ := 200000000000000000000
  ⟨row1 ⟨(4 - (j : ℤ)) * (piN * dD / k), 0, 0, 0⟩ (dD * d * d / (p.R * p.R) + 3),
    Nat.blt 0 p.R && Nat.ble (2 * d) p.R && (Nat.beq j 3 || Nat.beq j 5)⟩

def cP2 (f : Five) : Sc := ((f.c3'.mul f.I).sm 4).add ((f.c2.mul (f.K.mul (f.K.mul f.K))).sm 2)
def cP1 (f : Five) : Sc := (f.c1.mul f.K).sm 4
def cCon (f : Five) : Sc :=
  (((cP2 f).mul (f.K.mul f.K)).add (((cP1 f).mul (f.K.mul f.I)).sm 2)).add (f.I3.sm (-1))
def cO (f : Five) : Sc :=
  ((f.K.mul (f.I.mul f.c1)).sm 16).add (((f.K.mul f.K).mul (f.K.mul f.K)).sm 4)

/-- The words without those that have exactly one factor t^n. -/
def cF (f : Five) : Nm :=
  let w1 := (f.gam.mul f.del).add (f.mu.sm (-1))
  let w2 := f.gg.mul ((f.gg.mul w1).add (f.lam.sm (-2)))
  let inner := (((f.gam.mul f.gam).sc (cP2 f)).add (w2.sc (cP1 f))).add f.nu
  f.up.mul (inner.add (Nm.cst (cCon f)))
def cH (f : Five) : Nm := f.up.mul f.gam

/-- The words with a factor t^n: cos 2πn times the value of e^(3s/2) γ. -/
def cV3 (f : Five) (p : Pl) (c : CellC) : Sc :=
  let H := cH f
  let v2 := f.c2.mul (H.val p c.pole (fun j m => Nat.beq m 0 || (Nat.beq m 1 && (Nat.beq j c.q))) 2 5)
  if Nat.beq c.q 0 then v2 else
    let w := word H.rs c.q 1
    v2.add ((p.quart c.q).mul ⟨row1 w.1 w.2, true⟩)

def cFar (f : Five) (p : Pl) (c : CellC) : Sc :=
  let Ea := f.E.mul f.a
  let Eaa := Ea.mul f.a
  let i2 := Fm.int p 3 1 c.h2 (Eaa.sc (cP2 f))
  let i4 := Fm.int p 1 1 c.h4 ((((Ea.mul f.lead).sm 2).add ((Eaa.mul f.ab).sm (-1))).sc (cP1 f))
  let i5 := Fm.int p 1 0 c.h5 ((Eaa.mul f.mid).sc (cP1 f))
  let i0 := Fm.int p 0 1 c.h0 f.tl
  (i2.add (i4.add i5)).add (i0.sm (-1))

/-- C₅ in the scaled units, multiplied by ν if `pole`. -/
def cFiveV (f : Five) (p : Pl) (c : CellC) : Sc :=
  let v1 := (cF f).val p c.pole (fun _ m => Nat.beq m 1) 2 5
  (v1.add (((cO f).mul (cV3 f p c)).sm (-1))).add ((cFar f p c).nu c.pole)

end FHTZeros.TM
