import FHTZeros.DProgram
import FHTZeros.SevenProgram

/-!
# The program for D₇

The first variation of the chain of C₇. Names with a 2 are variations.
-/

namespace FHTZeros.TM

structure CellE where
  l5 : List V4
  m2 : List V4
  l52 : List V4
  m22 : List V4
  t72 : List V4
  h1 : List V4
  h2 : List V4
  h3 : List V4
  h4 : List V4
  h5 : List V4
  h6 : List V4
  h7 : List V4

/-- Near the bang: the products that occur in the functions of order 7. -/
structure Near9 where
  X : Nm
  w : Nm
  am : Nm
  X2 : Nm
  w2 : Nm
  am2 : Nm
  T : Nm
  T2 : Nm
  l5 : Nm
  l52 : Nm
  h : Nm
  m2 : Nm
  m22 : Nm
  Q : Nm
  Q2 : Nm

def near9 (p : Pl) (f : Five) (g : DChain) : Near9 :=
  let X := f.gd
  let X2 := (g.gg.mul f.del).add (f.gg.mul g.del)
  let w := f.gg.mul X
  let w2 := (g.gg.mul X).add (f.gg.mul X2)
  let am := f.gg.mul g.mid1
  let am2 := (g.gg.mul g.mid1).add (f.gg.mul g.mid2)
  let T := (Nm.cst f.I3).add (f.nu.sm (-1))
  let T2 := (Nm.cst g.I3).add (g.nu.sm (-1))
  let lg2 := ((f.up.mul X).pr p 3).add ((f.up.mul X2).pr p 1)
  let c32 := ((((g.gg.mul f.lg).add (f.gg.mul lg2)).add ((g.hh.mul f.del).add (f.hh.mul g.del))).sm (-8)).add
    ((X.mul X2).sm 8)
  let u3 := f.up.mul f.c3
  let l5 := u3.pr p 1
  let l52 := (u3.pr p 3).add ((f.up.mul c32).pr p 1)
  let h := ((am.add f.hh).sm (-8)).add (w.sm 4)
  let h2 := ((am2.add g.hh).sm (-8)).add (w2.sm 4)
  let uh := f.up.mul h
  let m2 := uh.pr p 1
  let m22 := (uh.pr p 3).add ((f.up.mul h2).pr p 1)
  let Q := ((f.gg.mul f.lg).sm 8).add m2
  let Q2 := (((g.gg.mul f.lg).add (f.gg.mul lg2)).sm 8).add m22
  ⟨X, w, am, X2, w2, am2, T, T2, l5, l52, h, m2, m22, Q, Q2⟩

/-- The function under the last tail, and its variation, without the factor t^n. -/
def near9c (p : Pl) (f : Five) (g : DChain) (z : Near9) : Nm × Nm :=
  let lg2 := ((f.up.mul z.X).pr p 3).add ((f.up.mul z.X2).pr p 1)
  let s := f.lg.add ((f.del.mul z.X).sm (-1))
  let s2 := lg2.add (((g.del.mul z.X).add (f.del.mul z.X2)).sm (-1))
  let r := (z.X.mul z.X).add ((f.gg.mul f.lg).sm (-2))
  let r2 := ((z.X.mul z.X2).add (((g.gg.mul f.lg).add (f.gg.mul lg2)).sm (-1))).sm 2
  ((((f.hh.mul s).sm 16).add ((z.X.mul r).sm 8)).add (((f.gg.mul z.l5).add (f.del.mul z.T)).sm (-2)),
    ((((g.hh.mul s).add (f.hh.mul s2)).sm 16).add (((z.X2.mul r).add (z.X.mul r2)).sm 8)).add
      ((((g.gg.mul z.l5).add (f.gg.mul z.l52)).add ((g.del.mul z.T).add (f.del.mul z.T2))).sm (-2)))

structure NineF where
  nu : Nm
  I : Sc
  l5 : Fm
  l52 : Fm
  m2 : Fm
  m22 : Fm
  t72 : Fm
  c6 : Sc
  c7 : Sc

def nine (p : Pl) (f : Five) (g : DChain) (z : Near9) (c : CellE) : NineF :=
  let e1 := f.ex.at1
  let cc := near9c p f g z
  let nu := ((f.ex.mul cc.1).pr p 3).add ((f.ex.mul cc.2).pr p 1)
  let t := f.ab
  let t2 := (g.a.mul f.b).add (f.a.mul g.b)
  let al := f.a.mul f.lagg
  let al2 := (g.a.mul f.lagg).add (f.a.mul g.lagg)
  let c3f := ((al.add (f.lead.mul f.b)).sm (-8)).add ((t.mul t).sm 4)
  let c3g := ((al2.add ((g.lead.mul f.b).add (f.lead.mul g.b))).sm (-8)).add ((t.mul t2).sm 8)
  let l5 := Fm.lg p 5 0 c.l5 c3f (e1.mul z.l5.at1)
  let l52 := Fm.lg p 7 2 c.l52 (c3f.add c3g) (e1.mul z.l52.at1)
  let w := f.a.mul t
  let w2 := (g.a.mul t).add (f.a.mul t2)
  let hf := (Fm.uu.mul ((w.sm 4).add (f.lead.sm (-8)))).add ((f.a.mul f.mid).sm (-8))
  let hg := (Fm.uu.mul ((w2.sm 4).add (g.lead.sm (-8)))).add (((g.a.mul f.mid).add (f.a.mul g.mid)).sm (-8))
  let m2 := Fm.pr p 4 2 c.m2 hf z.m2.at1
  let m22 := Fm.pr p 6 4 c.m22 (hf.add hg) z.m22.at1
  let s := f.lagg.add ((t.mul f.b).sm (-1))
  let s2 := g.lagg.add (((t2.mul f.b).add (t.mul g.b)).sm (-1))
  let r := (t.mul t).add (al.sm (-2))
  let r2 := ((t.mul t2).add (al2.sm (-1))).sm 2
  let c7f := (((f.lead.mul s).sm 16).add ((t.mul r).sm 8)).add (((f.a.mul l5).add (f.b.mul f.tl)).sm (-2))
  let c7g := ((((g.lead.mul s).add (f.lead.mul s2)).sm 16).add (((t2.mul r).add (t.mul r2)).sm 8)).add
    ((((g.a.mul l5).add (f.a.mul l52)).add ((g.b.mul f.tl).add (f.b.mul g.tl))).sm (-2))
  let t72 := Fm.tl p 9 2 c.t72 (c7f.add c7g)
  let I := (e1.mul t72.at1).add nu.at1
  let c6 := (((g.c5.mul f.c1).sm 2)).add (g.c4.sm (-1))
  let c7 := (((c6.mul f.c1).sm 2)).add (g.c5.sm (-1))
  ⟨nu, I, l5, l52, m2, m22, t72, c6, c7⟩

/-! The numbers in front of the functions -/

def eY1 (f : Five) (g : DChain) (h : NineF) : Sc :=
  let K2 := f.K.mul f.K
  let KI := (g.K.mul f.I).add (f.K.mul g.I)
  let K4 := (K2.mul f.K).mul (f.K.mul g.K)
  ((((f.c2.mul (K2.mul g.I)).sm 4).add ((f.c3'.mul K4).sm 4)).add
    (((g.c4.mul (f.K.mul (f.I.mul g.K))).sm 16).add ((g.c5.mul K4).sm 6))).add
    (((h.c6.mul (f.K.mul KI)).sm 8).add ((h.c7.mul g.I3).sm (-1)))
def eA (f : Five) (g : DChain) : Sc :=
  let K2 := f.K.mul f.K
  (((g.c5.mul f.I3).sm (-1)).add ((g.c4.mul (f.I.mul K2)).sm 8)).add
    (((f.c3'.mul ((K2.mul f.K).mul K2)).sm 2).add ((f.c2.mul (f.I.mul K2)).sm 4))
def eY2 (f : Five) (g : DChain) : Sc :=
  let K3 := f.K.mul (f.K.mul g.K)
  ((f.c2.add (g.c4.sm 2)).mul K3).add ((g.c5.mul g.I).sm 2)
def eB (f : Five) : Sc := ((f.c3'.mul f.I).sm 2).add (f.c2.mul (f.K.mul (f.K.mul f.K)))

def dNear7 (f : Five) (g : DChain) (z : Near9) (h : NineF) : Nm :=
  let y1 := f.gg.mul f.gg
  let y12 := (f.gg.mul g.gg).sm 2
  let e := (f.hh.sm 2).add (z.am.add (z.w.sm (-1)))
  let e2 := (g.hh.sm 2).add (z.am2.add (z.w2.sm (-1)))
  let y2 := (f.gg.mul e).sm 4
  let y22 := ((g.gg.mul e).add (f.gg.mul e2)).sm 4
  let gQ := f.gg.mul z.Q
  let y3 := ((f.hh.mul ((f.hh.sm 8).add ((z.w.sm (-24)).add (z.am.sm 16)))).add
    (z.w.mul ((z.w.sm 10).add (z.am.sm (-8))))).add ((f.gg.mul (gQ.add (z.T.sm 2))).sm (-1))
  let y32 := (((g.hh.mul ((f.hh.sm 16).add ((z.w.sm (-24)).add (z.am.sm 16)))).add
    (z.w2.mul ((z.w.sm 20).add ((f.hh.sm (-24)).add (z.am.sm (-8)))))).add
    (z.am2.mul ((f.hh.sm 16).add (z.w.sm (-8))))).add
    (((g.gg.mul (gQ.add z.T)).sm (-2)).add ((f.gg.mul ((f.gg.mul z.Q2).add (z.T2.sm 2))).sm (-1)))
  f.up.mul (((((y1.sc (eY1 f g h)).add (y12.sc (eA f g))).add ((y2.sc (eY2 f g)).add (y22.sc (eB f)))).add
    ((y3.sc (f.c3'.mul g.K)).add (y32.sc (f.c1.mul f.K)))).add ((Nm.cst h.I).add (h.nu.sm (-1))))

def dFar7 (f : Five) (g : DChain) (h : NineF) (p : Pl) (c : CellE) : Sc :=
  let t := f.ab
  let t2 := (g.a.mul f.b).add (f.a.mul g.b)
  let w := f.a.mul t
  let w2 := (g.a.mul t).add (f.a.mul t2)
  let am := f.a.mul f.mid
  let am2 := (g.a.mul f.mid).add (f.a.mul g.mid)
  let l := f.lead
  let l2 := g.lead
  let e := (Fm.uu.mul ((l.sm 2).add (w.sm (-1)))).add am
  let e2 := (Fm.uu.mul ((l2.sm 2).add (w2.sm (-1)))).add am2
  let ag := f.a.mul f.lagg
  let ag2 := (g.a.mul f.lagg).add (f.a.mul g.lagg)
  let y30 := ((l.mul ((l.sm 8).add (w.sm (-24)))).add ((w.mul w).sm 10)).add
    ((f.a.mul (((f.a.mul ag).sm 4).add f.tl)).sm (-2))
  let y31 := am.mul ((l.sm 16).add (w.sm (-8)))
  let y3 := (Fm.uu.mul ((Fm.uu.mul y30).add y31)).add ((f.a.mul (f.a.mul h.m2)).sm (-1))
  let y40 := ((l2.mul ((l.sm 16).add (w.sm (-24)))).add (w2.mul ((w.sm 20).add (l.sm (-24))))).add
    (((g.a.mul (((f.a.mul ag).sm 8).add f.tl)).add (f.a.mul (((f.a.mul ag2).sm 4).add g.tl))).sm (-2))
  let y41 := (am2.mul ((l.sm 16).add (w.sm (-8)))).add (am.mul ((l2.sm 16).add (w2.sm (-8))))
  let y42 := (f.a.mul (((g.a.mul h.m2).sm 2).add (f.a.mul h.m22))).sm (-1)
  let y4 := (Fm.uu.mul ((Fm.uu.mul y40).add y41)).add y42
  let i1 := Fm.int p 7 5 c.h1 ((f.E.mul (f.a.mul f.a)).sc (eY1 f g h))
  let i2 := Fm.int p 5 3 c.h2 ((f.E.mul ((f.a.mul g.a).sm 2)).sc (eA f g))
  let i3 := Fm.int p 5 4 c.h3 ((f.E.mul ((f.a.mul e).sm 4)).sc (eY2 f g))
  let i4 := Fm.int p 3 2 c.h4 ((f.E.mul (((g.a.mul e).add (f.a.mul e2)).sm 4)).sc (eB f))
  let i5 := Fm.int p 3 3 c.h5 ((f.E.mul y3).sc (f.c3'.mul g.K))
  let i6 := Fm.int p 1 1 c.h6 ((f.E.mul y4).sc (f.c1.mul f.K))
  let i7 := Fm.int p 0 3 c.h7 h.t72
  ((i1.add i2).add (i3.add i4)).add ((i5.add i6).add i7)

/-- D₇ in the scaled units. -/
def dSevenV (f : Five) (g : DChain) (p : Pl) (c : CellE) : Sc :=
  let z := near9 p f g
  let h := nine p f g z c
  ((dNear7 f g z h).val p false (fun _ _ => false) 6 9).add (dFar7 f g h p c)

end FHTZeros.TM
