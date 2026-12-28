import FHTZeros.FiveProgram

/-!
# The program for C₇

`Seven` continues `Five`. At the bang every function is split by the number of factors t^n in its
words. So the words with one factor and those with three factors stand alone: with one factor they are
cos 3πn times one function, with three factors cos 2πn times one function.
-/

namespace FHTZeros.TM

/-- The function 1/s. -/
def Fm.uu : Fm :=
  mkA (⟨4611686018427387904, 0, 0, 0⟩ :: ⟨4611686018427387904, 0, 0, 0⟩ :: List.replicate (nN - 2) V4.z) 0 true

structure CellS where
  l5 : List V4
  m2 : List V4
  t7 : List V4
  h1 : List V4
  h2 : List V4
  h3 : List V4
  h4 : List V4
  pole : Bool
  /-- the exponent j of the word with one factor that meets cos 3πn = 0, or 0 -/
  q1 : ℕ
  /-- the same for three factors and cos 2πn = 0 -/
  q3 : ℕ

/-- The functions near the bang, split by the number of letters. -/
structure Near7 where
  X : Nm
  l2 : Nm
  L3 : Nm
  l3 : Nm
  q3 : Nm
  q4 : Nm
  n4 : Nm
  n5 : Nm
  r4 : Nm
  r5 : Nm
  M4 : Nm
  R4 : Nm
  R5 : Nm
  R6 : Nm
  c4 : Nm
  c5 : Nm
  c6 : Nm

def near7 (p : Pl) (f : Five) : Near7 :=
  let g := f.gam
  let d := f.del
  let mu := f.mu
  let X := g.mul d
  let l2 := X.add (mu.sm (-1))
  let L3 := (f.ex.mul X).pr p 1
  let l3 := (f.up.mul X).pr p 1
  let dX := d.mul X
  let dm := d.mul mu
  let gl := g.mul l3
  let Ld := L3.mul d
  let XX := X.mul X
  let q3 := (l3.sm 8).add ((dX.sm 4).add (dm.sm (-8)))
  let q4 := ((gl.add Ld).sm (-8)).add (XX.sm 4)
  let n4 := (f.ex.mul q3).pr p 1
  let n5 := (f.ex.mul q4).pr p 1
  let r4 := (f.up.mul q3).pr p 1
  let r5 := (f.up.mul q4).pr p 1
  let gX := g.mul X
  let gm := g.mul mu
  let M4 := (f.up.mul ((gX.sm 4).add ((gm.add L3).sm (-8)))).pr p 1
  let Xm := X.mul mu
  let S := ((XX.sm 2).add ((Xm.add ((mu.mul mu).sm (-1))).sm 8)).add ((gl.sm (-8)).add (M4.sm (-1)))
  let R4 := S.add ((Ld.sm (-8)).add (n4.sm 2))
  let R5 := ((g.mul (S.add n4)).sm (-2)).add (((L3.mul X).sm 16).add (n5.sm 2))
  let R6 := (L3.mul ((L3.sm 8).add ((gm.sm 16).add (gX.sm (-24))))).add
    (g.mul ((g.mul (S.add ((l2.mul l2).sm 8))).add (n5.sm (-2))))
  let c4 := (d.mul ((l3.sm 16).add (dm.sm (-8)))).add (r4.sm (-2))
  let c5 := ((d.mul ((Xm.sm 16).add ((Ld.sm (-8)).add (n4.sm 2)))).add ((g.mul r4).sm 2)).add
    (((l3.mul (X.add mu)).sm (-16)).add (r5.sm (-2)))
  let c6 := (((L3.mul (dX.add (l3.sm (-1)))).sm 16).add (X.mul ((gl.sm 16).add (XX.sm (-8))))).add
    (((d.mul n5).add (g.mul r5)).sm 2)
  ⟨X, l2, L3, l3, q3, q4, n4, n5, r4, r5, M4, R4, R5, R6, c4, c5, c6⟩

structure Seven where
  n7 : Nm
  l5 : Fm
  m2 : Fm
  t7 : Fm
  I7 : Sc
  x4 : Sc
  x8 : Sc
  x10 : Sc
  K2 : Sc
  K3 : Sc

def seven (p : Pl) (f : Five) (w : Near7) (c : CellS) : Seven :=
  let e1 := f.ex.at1
  let K2 := f.K.mul f.K
  let K3 := K2.mul f.K
  let n7 := (f.ex.mul (((w.c4.sc K2).add (w.c5.sc f.K)).add w.c6)).pr p 1
  let c3f := (((f.a.mul f.lagg).add (f.lead.mul f.b)).sm (-8)).add ((f.ab.mul f.ab).sm 4)
  let l5n := (((f.del.mul f.del).sc (f.I.sm (-4))).add (w.r4.sc f.K)).add w.r5
  let l5 := Fm.lg p 5 0 c.l5 c3f (e1.mul l5n.at1)
  let m2n := ((f.del.sc (f.I.sm (-8))).add ((f.del.mul f.del).sc (K2.sm (-2)))).add
    ((w.l3.sc (f.K.sm 8)).add w.M4)
  let m2 := Fm.pr p 4 2 c.m2
    ((Fm.uu.mul (((f.a.mul f.ab).sm 4).add (f.lead.sm (-8)))).add ((f.a.mul f.mid).sm (-8))) m2n.at1
  let c7f := (((f.lead.mul (f.lagg.add ((f.ab.mul f.b).sm (-1)))).sm 16).add
    ((f.ab.mul ((f.ab.mul f.ab).add ((f.a.mul f.lagg).sm (-2)))).sm 8)).add
    (((f.a.mul l5).add (f.b.mul f.tl)).sm (-2))
  let t7 := Fm.tl p 7 0 c.t7 c7f
  let nu := ((w.l2.sc (f.I3.sm (-2))).add (w.n4.sc (f.I.sm (-2)))).add n7
  let I7 := (e1.mul t7.at1).add nu.at1
  let x4 := f.c2
  let x8 := x4.dbl
  let x10 := ((x8.mul f.c1).sm 2).add (f.c3'.sm (-1))
  ⟨n7, l5, m2, t7, I7, x4, x8, x10, K2, K3⟩

/-- 2 cos 3πn I + cos 2πn K³ -/
def sB (f : Five) (g : Seven) : Sc := ((f.c3'.mul f.I).sm 2).add (g.x4.mul g.K3)
def sA (f : Five) (g : Seven) : Sc :=
  (((g.x10.mul f.I3).sm (-1)).add ((g.x8.mul (f.I.mul g.K2)).sm 8)).add
    (((f.c3'.mul (g.K3.mul g.K2)).sm 2).add ((g.x4.mul (f.I.mul g.K2)).sm 4))
def sP (f : Five) : Sc := f.c1.mul f.K
def sCon (f : Five) (g : Seven) : Sc :=
  ((g.I7.add ((sA f g).mul g.K2)).add (((sB f g).mul (f.I.mul f.K)).sm 8)).add
    ((sP f).mul (((f.I.mul f.I).sm 8).add ((f.K.mul f.I3).sm (-2))))
def sO1 (f : Five) (g : Seven) : Sc :=
  (((g.x4.mul (f.K.mul f.I3)).sm 4).add ((f.c1.mul (f.I.mul g.K3)).sm (-32))).add
    (((g.K3.mul g.K3).sm (-4)).add ((f.I.mul f.I).sm (-16)))
def sO3 (f : Five) (g : Seven) : Sc :=
  ((f.c1.mul (f.I.mul f.K)).sm 32).add ((g.K2.mul g.K2).sm 8)
def sL (f : Five) (g : Seven) : Sc :=
  (((sB f g).mul g.K2).sm (-4)).add ((((sP f).mul (f.I.mul f.K)).sm (-16)).add (f.I3.sm 2))

/-- The words without those that have one or three factors t^n. -/
def cF7 (f : Five) (w : Near7) (g : Seven) : Nm :=
  let e := f.gam.mul ((w.L3.sm (-8)).add ((f.gam.mul w.l2).sm 4))
  let r := ((w.R4.sc g.K2).add (w.R5.sc f.K)).add w.R6
  let s1 := ((f.gam.mul f.gam).sc (sA f g)).add (w.l2.sc (sL f g))
  let s2 := (e.sc (sB f g)).add (r.sc (sP f))
  f.up.mul ((s1.add s2).add (((w.n4.sc (f.I.sm 2)).add (g.n7.sm (-1))).add (Nm.cst (sCon f g))))

/-- cos aπn / (j − 4 − 2a n), a = 2 or 3, near a zero of both, j odd -/
def Pl.quar (p : Pl) (a j : ℕ) : Sc :=
  let d := (2 * a * p.N0 - ((j : ℤ) - 4) * p.R).natAbs + 2 * a * p.W.natAbs
  let k : ℤ := 200000000000000000000
  ⟨row1 ⟨(if j % 4 == 1 then 1 else -1) * (piN * dD / k), 0, 0, 0⟩ (dD * d * d / (p.R * p.R) + 3),
    Nat.blt 0 p.R && Nat.ble (2 * d) p.R && Nat.beq (j % 2) 1⟩

/-- cos aπn times the value of a function whose words all have m factors. -/
def cVq (p : Pl) (pole : Bool) (a m q : ℕ) (x : Sc) (H : Nm) : Sc :=
  let v := x.mul (H.val p pole (fun j i => !(Nat.beq i m) || Nat.beq j q) 4 7)
  if Nat.beq q 0 then v else
    let w := word H.rs q m
    v.add ((p.quar a q).mul ⟨row1 w.1 w.2, true⟩)

def cFar7 (f : Five) (g : Seven) (p : Pl) (c : CellS) : Sc :=
  let w := f.a.mul f.ab
  let am := f.a.mul f.mid
  let i1 := Fm.int p 5 3 c.h1 ((f.E.mul (f.a.mul f.a)).sc (sA f g))
  let i2 := Fm.int p 3 2 c.h2
    ((f.E.mul (f.a.mul ((Fm.uu.mul ((f.lead.sm 2).add (w.sm (-1)))).add am))).sc ((sB f g).sm 4))
  let z := ((f.lead.mul ((f.lead.sm 8).add (w.sm (-24)))).add ((w.mul w).sm 10)).add
    ((f.a.mul (((f.a.mul (f.a.mul f.lagg)).sm 4).add f.tl)).sm (-2))
  let y := am.mul ((f.lead.sm 16).add (w.sm (-8)))
  let i3 := Fm.int p 1 1 c.h3 ((f.E.mul
    ((Fm.uu.mul ((Fm.uu.mul z).add y)).add ((f.a.mul (f.a.mul g.m2)).sm (-1)))).sc (sP f))
  let i4 := Fm.int p 0 3 c.h4 g.t7
  (i1.add i2).add (i3.add i4)

/-- C₇ in the scaled units, multiplied by ν if `pole`. -/
def cSevenV (f : Five) (p : Pl) (c : CellS) : Sc :=
  let w := near7 p f
  let g := seven p f w c
  let v1 := (cF7 f w g).val p c.pole (fun _ m => Nat.beq m 1 || Nat.beq m 3) 4 7
  let v2 := (sO1 f g).mul (cVq p c.pole 3 1 c.q1 f.c3' (f.up.mul f.gam))
  let v3 := (sO3 f g).mul (cVq p c.pole 2 3 c.q3 g.x4 (f.up.mul w.L3))
  (v1.add (v2.add v3)).add ((cFar7 f g p c).nu c.pole)

end FHTZeros.TM
