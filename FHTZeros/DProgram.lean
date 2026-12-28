import FHTZeros.FiveProgram

/-!
# The program for D₅

The first variation of the chain: one letter t^n is replaced by the letter t^(3n+2) of the next order.
Names with a 2 are variations.
-/

namespace FHTZeros.TM

structure CellD where
  a : List V4
  b : List V4
  lead : List V4
  lagg : List V4
  mid : List V4
  tl : List V4
  h1 : List V4
  h2 : List V4
  h3 : List V4
  h4 : List V4
  h5 : List V4
  h6 : List V4
  h7 : List V4

/-- The variations, at the bang and far out. -/
structure DChain where
  gg : Nm
  del : Nm
  lam : Nm
  hh : Nm
  mid1 : Nm
  mid2 : Nm
  nu : Nm
  K : Sc
  I : Sc
  I3 : Sc
  a : Fm
  b : Fm
  lead : Fm
  lagg : Fm
  mid : Fm
  tl : Fm
  c4 : Sc
  c5 : Sc

def dchain (p : Pl) (f : Five) (c : CellD) : DChain :=
  let e1 := f.ex.at1
  let gam := f.ex.pr p 3
  let a := Fm.tl p 3 2 c.a Fm.one
  let K := (e1.mul a.at1).add gam.at1
  let gg := (Nm.cst K).add (gam.sm (-1))
  let del := f.up.pr p 3
  let b := Fm.lg p 3 2 c.b Fm.one (e1.mul del.at1)
  let gd := (gg.mul f.del).add (f.gg.mul del)
  let lam := ((f.ex.mul f.gd).pr p 3).add ((f.ex.mul gd).pr p 1)
  let ab := (a.mul f.b).add (f.a.mul b)
  let pab := f.ab.add ab
  let lead := Fm.tl p 5 2 c.lead pab
  let I := (e1.mul lead.at1).add lam.at1
  let hh := (Nm.cst I).add (lam.sm (-1))
  let lg := ((f.up.mul f.gd).pr p 3).add ((f.up.mul gd).pr p 1)
  let lagg := Fm.lg p 5 2 c.lagg pab (e1.mul lg.at1)
  let an := f.up.mul f.gg
  let mid1 := an.pr p 1
  let mid2 := ((f.up.mul gg).pr p 1).add (an.pr p 3)
  let mid := Fm.pr p 4 3 c.mid (a.add f.a) mid2.at1
  let c3 := ((((gg.mul f.lg).add (f.gg.mul lg)).add ((hh.mul f.del).add (f.hh.mul del))).sm (-8)).add
    ((f.gd.mul gd).sm 8)
  let c3f := (((f.a.mul f.lagg).add (f.lead.mul f.b)).sm (-8)).add ((f.ab.mul f.ab).sm 4)
  let c3g := ((((a.mul f.lagg).add (f.a.mul lagg)).add ((lead.mul f.b).add (f.lead.mul b))).sm (-8)).add
    ((f.ab.mul ab).sm 8)
  let tl := Fm.tl p 7 2 c.tl (c3f.add c3g)
  let nu := ((f.ex.mul f.c3).pr p 3).add ((f.ex.mul c3).pr p 1)
  let I3 := (e1.mul tl.at1).add nu.at1
  let c4 := f.c2.dbl
  let c5 := ((c4.mul f.c1).sm 2).add (f.c3'.sm (-1))
  ⟨gg, del, lam, hh, mid1, mid2, nu, K, I, I3, a, b, lead, lagg, mid, tl, c4, c5⟩

def dA (f : Five) (g : DChain) : Sc :=
  ((g.c5.mul g.I).sm 4).add ((((g.c4.sm 2).add f.c2).mul ((f.K.mul f.K).mul g.K)).sm 2)
def dB (f : Five) : Sc := ((f.c3'.mul f.I).sm 8).add ((f.c2.mul (f.K.mul (f.K.mul f.K))).sm 4)
def dC (f : Five) (g : DChain) : Sc := f.c3'.mul g.K
def dE (f : Five) : Sc := f.c1.mul f.K

/-- X near the bang, without e^(3s/2). -/
def dX (f : Five) (g : DChain) : Nm :=
  f.gg.mul (((f.gg.mul (g.mid1.add (f.gd.sm (-1)))).sm 4).add (f.hh.sm 8))
def dY (f : Five) (g : DChain) : Nm :=
  (g.gg.mul (((f.gg.mul ((g.mid1.sm 2).add (f.gd.sm (-3)))).sm 4).add (f.hh.sm 8))).add
    (f.gg.mul (((f.gg.mul (g.mid2.add ((f.gg.mul g.del).sm (-1)))).sm 4).add (g.hh.sm 8)))

def dNear (f : Five) (g : DChain) : Nm :=
  f.up.mul (((((f.gg.mul f.gg).sc (dA f g)).add ((f.gg.mul g.gg).sc (dB f))).add
    (((dX f g).sc (dC f g)).add ((dY f g).sc (dE f)))).add (g.nu.add ((Nm.cst g.I3).sm (-1))))

def dFar (f : Five) (g : DChain) (p : Pl) (c : CellD) : Sc :=
  let Ea := f.E.mul f.a
  let Eaa := Ea.mul f.a
  let Ev := f.E.mul g.a
  let Eva := Ev.mul f.a
  let i1 := Fm.int p 5 3 c.h1 (Eaa.sc (dA f g))
  let i2 := Fm.int p 3 1 c.h2 (Eva.sc (dB f))
  let i3 := Fm.int p 3 2 c.h3 (((Eaa.mul f.mid).sm 4).sc (dC f g))
  let i4 := Fm.int p 3 3 c.h4 ((((Ea.mul f.lead).sm 8).add ((Eaa.mul f.ab).sm (-4))).sc (dC f g))
  let i5 := Fm.int p 1 0 c.h5 ((((Eva.mul f.mid).sm 8).add ((Eaa.mul g.mid).sm 4)).sc (dE f))
  let i6 := Fm.int p 1 1 c.h6 (((((Ev.mul f.lead).add (Ea.mul g.lead)).sm 8).add
    (((Eva.mul f.ab).sm (-12)).add ((Eaa.mul (f.a.mul g.b)).sm (-4)))).sc (dE f))
  let i7 := Fm.int p 0 1 c.h7 g.tl
  ((i1.add i2).add (i3.add i4)).add ((i5.add i6).add (i7.sm (-1)))

/-- D₅ in the scaled units. -/
def dFiveV (f : Five) (g : DChain) (p : Pl) (c : CellD) : Sc :=
  ((dNear f g).val p false (fun _ _ => false) 4 7).add (dFar f g p c)

end FHTZeros.TM
