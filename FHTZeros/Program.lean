import FHTZeros.Rows

/-!
# The program: scalars, series at the bang, Chebyshev sums far out

Only the computation. What the results mean is proved in the following modules.
All numbers are integers, in units of 1/`dD`. The place is n = (N0 + Wν)/R with |ν| ≤ 1.
The rate of the exponentials is 3/2: time is measured in units of 3/4.
-/

namespace FHTZeros.TM
set_option linter.unusedVariables false

/-- An interval in n. -/
structure Pl where
  N0 : ℤ
  W : ℤ
  R : ℕ

/-! ### Scalars -/

def Sc.of (w : V4) (e : ℕ) : Sc := ⟨row1 w e, true⟩
def Sc.int (k : ℤ) : Sc := Sc.of ⟨k * dD, 0, 0, 0⟩ 0
def V4.fd (k : ℤ) (w : V4) : V4 := ⟨w.a / k, w.b / k, w.c / k, w.d / k⟩
def Row.w0 (r : Row) : V4 := match r.F with
  | [] => V4.z
  | w :: _ => w
def Sc.dvn (k : ℕ) (s : Sc) : Sc := ⟨row1 (s.r.w0.fd k) (s.r.e / k + 5), s.g && Nat.blt 0 k⟩

/-! ### Cosines -/

def piN : ℤ := 314159265358979323846

/-- πn/4 -/
def Pl.x4 (p : Pl) : Sc :=
  let k : ℤ := 4 * p.R * 100000000000000000000
  Sc.of ⟨piN * p.N0 * dD / k, piN * p.W * dD / k, 0, 0⟩ 3

def cosH (y : Sc) : ℕ → Sc
  | 0 => Sc.int 1
  | k + 1 => (Sc.int 1).add (((y.mul (cosH y k)).dvn ((13 - 2 * k) * (14 - 2 * k))).sm (-1))

def Sc.dbl (c : Sc) : Sc := ((c.mul c).sm 2).add (Sc.int (-1))
def Pl.co (p : Pl) : Sc :=
  let x := p.x4
  let h := cosH (x.mul x) 7
  (h.add (Sc.of V4.z 1)).dbl.dbl

/-! ### Series at the bang -/

def jJ : ℕ := 16
/-- The rows of a product that are computed; the last ones only go into the error. -/
def jM : ℕ := 22

/-- Σ_{j<J} s^j p_j(x) + O(eps s^J), x = s^n. -/
structure Nm where
  rs : List Row
  ep : ℕ
  g : Bool

def adR : List Row → List Row → List Row
  | [], l => l
  | p :: k, [] => p :: k
  | p :: k, q :: l => p.add q :: adR k l

def Nm.add (f h : Nm) : Nm := ⟨adR f.rs h.rs, f.ep + h.ep, f.g && h.g⟩
def Nm.sm (k : ℤ) (f : Nm) : Nm := ⟨f.rs.map (Row.sm k), k.natAbs * f.ep, f.g⟩
def Nm.cst (s : Sc) : Nm := ⟨[s.r], 0, s.g⟩

/-- Σ (n_j + e_j) from j = k on. -/
def szR : List Row → ℕ
  | [] => 0
  | r :: l => r.n + r.e + szR l

/-- Σ_{i+k ≥ J} |f_i| |g_k|, i from J − c on. -/
def tlR (f h : List Row) : ℕ → ℕ
  | 0 => 0
  | c + 1 => ((rget f c).n + (rget f c).e) * szR (h.drop (jM - c)) + tlR f h c

def mulR (f h : List Row) : ℕ → List Row
  | 0 => []
  | k + 1 => let r := jM - (k + 1); let s := cvP f h r r; mkR (r + 1) s.1 s.2.1 :: mulR f h k

def mulB (f h : List Row) : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.blt (cvP f h k k).2.2 hH && mulB f h k

def Nm.mul (f h : Nm) : Nm :=
  let l := mulR f.rs h.rs jM
  ⟨l.take jJ, (tlR f.rs h.rs jM + szR f.rs * h.ep + f.ep * (szR h.rs + h.ep)) / dD + 1 + szR (l.drop jJ),
    f.g && h.g && mulB f.rs h.rs jM⟩

def scR (s : Row) : ℕ → List Row → List Row
  | _, [] => []
  | j, r :: l => mkR (j + 1) (s.P * r.P) (erm s r) :: scR s (j + 1) l
def scB (s : Row) : List Row → Bool
  | [] => true
  | r :: l => Nat.blt (s.n * r.n) hH && scB s l
def Nm.sc (s : Sc) (f : Nm) : Nm :=
  ⟨scR s.r 0 f.rs, (s.r.n + s.r.e) * f.ep / dD + 1, s.g && f.g && scB s.r f.rs⟩

/-- q with (A + Bν) q ≈ k w, and the size of the difference. -/
def V4.dv (k A B : ℤ) (w : V4) : V4 × ℕ :=
  let a := k * w.a / A
  let b := (k * w.b - B * a) / A
  let c := (k * w.c - B * b) / A
  let d := (k * w.d - B * c) / A
  (⟨a, b, c, d⟩, (k * w.a - A * a).natAbs + (k * w.b - B * a - A * b).natAbs +
    (k * w.c - B * b - A * c).natAbs + (k * w.d - B * c - A * d).natAbs + (B * d).natAbs)

/-- The words of row j of ∫ s^(d−1+dn) f, from the word m on. -/
def prW (p : Pl) (jd : ℕ) : ℕ → List V4 → List V4 × ℕ
  | _, [] => ([], 0)
  | md, w :: l =>
    let q := w.dv p.R (jd * p.R + md * p.N0) (md * p.W)
    let r := prW p jd (md + 1) l
    (q.1 :: r.1, q.2 + r.2)

def zrs : ℕ → List V4 → List V4
  | 0, l => l
  | k + 1, l => V4.z :: zrs k l

def mkF (l : List V4) (e : ℕ) : Row := ⟨pkL l, l, nL l, e⟩

def prR (p : Pl) (d : ℕ) : ℕ → List Row → List Row
  | _, [] => []
  | j, r :: l =>
    let q := prW p (j + d) d r.F
    mkF (zrs d q.1) ((q.2 + p.R * r.e) / (p.R * (j + d)) + 1) :: prR p d (j + 1) l

def zrR : ℕ → List Row → List Row
  | 0, l => l
  | k + 1, l => Row.zero :: zrR k l

/-- ∫₀^s y^(d−1) (y^n)^d f(y) dy -/
def Nm.pr (p : Pl) (d : ℕ) (f : Nm) : Nm :=
  let l := prR p d 0 f.rs
  ⟨zrR d (l.take (jJ - d)), f.ep + szR (l.drop (jJ - d)), f.g && Nat.blt 0 d && Nat.blt 0 p.R⟩

def sumW : List V4 → V4
  | [] => V4.z
  | w :: l => w.add (sumW l)
def sumR : List Row → V4 × ℕ
  | [] => (V4.z, 0)
  | r :: l => let s := sumR l; ((sumW r.F).add s.1, r.e + s.2)

/-- The value at s = 1. -/
def Nm.at1 (f : Nm) : Sc := let s := sumR f.rs; ⟨row1 s.1 (s.2 + f.ep), f.g⟩

/-- e^(±3s/2) -/
def expR (sg : ℤ) : ℕ → ℕ → ℤ → ℕ → List Row
  | 0, _, _, _ => []
  | k + 1, j, a, b => row1 ⟨a * dD / b, 0, 0, 0⟩ 1 :: expR sg k (j + 1) (a * sg * 3) (b * (2 * (j + 1)))
def Nm.exp (sg : ℤ) : Nm := ⟨expR sg jJ 0 1 1, 70, true⟩

/-! ### Chebyshev sums far out -/

def nN : ℕ := 20

/-- s^κ φ, φ a symmetric Laurent polynomial in z, 1/s = (2 + z + 1/z)/4. -/
structure Fm where
  r : Row
  g : Bool

def Fm.add (f h : Fm) : Fm := ⟨f.r.add h.r, f.g && h.g⟩
def Fm.sm (k : ℤ) (f : Fm) : Fm := ⟨f.r.sm k, f.g⟩

def Fm.mul (f h : Fm) : Fm :=
  let q := mkR (4 * nN - 3) (f.r.P * h.r.P) (erm f.r h.r)
  let l := q.F.drop (nN - 1)
  let m := l.take (2 * nN - 1)
  ⟨⟨pkL m, m, nL m, q.e + nL (q.F.take (nN - 1)) + nL (l.drop (2 * nN - 1))⟩,
    f.g && h.g && Nat.blt (f.r.n * h.r.n) hH⟩

def Fm.sc (s : Sc) (f : Fm) : Fm :=
  ⟨mkR (2 * nN - 1) (s.r.P * f.r.P) (erm s.r f.r), s.g && f.g && Nat.blt (s.r.n * f.r.n) hH⟩

/-- a₀ C₀ + a₁ C₁ + … as a Laurent polynomial. -/
def symL : List V4 → List V4
  | [] => []
  | a :: l => l.reverse ++ a.sm 2 :: l

/-- The coefficients k a_k + d_{k+1} of the derivative. -/
def dS : ℕ → List V4 → List V4
  | _, [] => []
  | k, a :: l =>
    let r := dS (k + 1) l
    (match r with
      | _ :: b :: _ => (a.sm k).add b
      | _ => a.sm k) :: r

def halfL : List V4 → List V4
  | [] => []
  | a :: l => l.reverse ++ a :: l

/-- The derivative, with one word 0 on each side. -/
def derL (A : List V4) : List V4 := halfL (dS 1 A.tail ++ [V4.z])

/-- The sum of the digits. -/
def nr : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, N =>
    let w := N % bB7
    let w1 := w / bB
    let w2 := w1 / bB
    let w3 := w2 / bB
    let w4 := w3 / bB
    let w5 := w4 / bB
    let w6 := w5 / bB
    da w + da w1 + da w2 + da w3 + da w4 + da w5 + da w6 + nr k (N / bB7)

/-- An affine function of ν. -/
structure Af where
  a : ℤ
  b : ℤ

def Af.pk (q : Af) : ℤ := q.a + (bB : ℤ) * q.b
def Af.n (q : Af) : ℕ := q.a.natAbs + q.b.natAbs

/-- The size of (α + βu)φ + R(b₁u + b₂u²)φ_u − Rγ, divided by R. -/
def resid (R : ℕ) (al be : Af) (b1 b2 : ℤ) (A : List V4) (G : Row) : ℕ × Bool :=
  let F := symL A
  let F' := derL A
  let P := pkL F
  let P' := pkL F'
  let z : ℤ := (bB7 : ℤ)
  let q : ℤ := 1 + 2 * z + z * z
  let X := z * (16 * z * al.pk + 4 * q * be.pk) * P + R * q * (16 * b1 * z + 4 * b2 * q) * P' -
    16 * R * z * z * G.P
  let n := nL F
  let n' := nL F'
  let M := 2 * nN + 3
  ((nr M (X + (off M : ℕ)).toNat) / (16 * R) + 1 + G.e,
    Nat.blt (16 * (al.n + be.n) * n + 64 * R * (b1.natAbs + b2.natAbs) * n' + 16 * R * G.n) hH &&
    Nat.beq A.length nN && Nat.blt 0 R)

def Pl.k (p : Pl) (ka kb : ℤ) : Af := ⟨ka * p.N0 + kb * p.R, ka * p.W⟩
def Pl.rate (p : Pl) : Af := ⟨3 * (p.R / 2 : ℕ), 0⟩
def Pl.ev (p : Pl) : Bool := Nat.beq (2 * (p.R / 2)) p.R

def Af.neg (q : Af) : Af := ⟨-q.a, -q.b⟩

/-- The norm of ∫ e^(−3(x−s)/2) (x/s)^m dx is `tcN` m / 3^(m+1). -/
def tcN : ℕ → ℕ
  | 0 => 2
  | m + 1 => 2 * (3 ^ (m + 1) + (m + 1) * tcN m)

def mkA (A : List V4) (e : ℕ) (g : Bool) : Fm := ⟨mkF (symL A) e, g⟩

/-- f' = (3/2) f − s^n g with e^(−3s/2) f → 0, f = s^κ φ, κ = ka n + kb ≤ m. -/
def Fm.tl (p : Pl) (ka kb : ℕ) (A : List V4) (G : Fm) : Fm :=
  let m := (ka * (p.N0 + p.W.natAbs) + kb * p.R + p.R - 1).toNat / p.R
  let r := resid p.R p.rate (p.k ka kb).neg 0 1 A G.r
  mkA A (r.1 * tcN m / 3 ^ (m + 1) + 1) (G.g && r.2 && p.ev &&
    decide (ka * p.N0 + ka * p.W.natAbs + kb * p.R ≤ m * p.R))

/-- The difference to the start value. -/
def dst (A : List V4) (f1 : Sc) : ℕ := ((sumW (symL A)).add (f1.r.w0.sm (-1))).n + f1.r.e

/-- f' = s^n g − (3/2) f, f(1) = f1. -/
def Fm.lg (p : Pl) (ka kb : ℕ) (A : List V4) (G : Fm) (f1 : Sc) : Fm :=
  let r := resid p.R p.rate (p.k ka kb) 0 (-1) A G.r
  mkA A (r.1 + dst A f1) (G.g && r.2 && f1.g && p.ev)

/-- f' = s^n g, f(1) = f1, κ = ka n + kb, kb ≥ 1. -/
def Fm.pr (p : Pl) (ka kb : ℕ) (A : List V4) (G : Fm) (f1 : Sc) : Fm :=
  let r := resid p.R (p.k ka kb) ⟨0, 0⟩ (-1) 0 A G.r
  mkA A (r.1 + dst A f1) (G.g && r.2 && f1.g && Nat.blt 0 kb)

/-- ∫₀¹ u^σ φ(u) du, σ = ka n + kb. -/
def Fm.int (p : Pl) (ka kb : ℕ) (A : List V4) (G : Fm) : Sc :=
  let r := resid p.R (p.k ka (kb + 1)) ⟨0, 0⟩ 1 0 A G.r
  ⟨row1 (sumW (symL A)) r.1, G.g && r.2⟩

def Fm.at1 (f : Fm) : Sc := ⟨row1 (sumW f.r.F) f.r.e, f.g⟩
def Fm.one : Fm := mkA [⟨2147483648, 0, 0, 0⟩, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z,
  V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z, V4.z] 0 true

/-! ### The finite part of the words -/

/-- For one word: its share, its error, a lower bound for the denominator. With `pole` everything is
multiplied by ν. -/
def wVal (p : Pl) (pole : Bool) (jc mp : ℤ) (w : V4) : V4 × ℕ × ℕ :=
  let A := jc * p.R + mp * p.N0
  let B := mp * p.W
  if A == 0 then (V4.fd B ⟨p.R * w.a, p.R * w.b, p.R * w.c, p.R * w.d⟩, 4,
    if pole then B.natAbs else 0)
  else
    let q := w.dv p.R A B
    let m := A.natAbs - B.natAbs
    if pole then (⟨0, q.1.a, q.1.b, q.1.c⟩, q.2 / m + 1 + q.1.d.natAbs, m)
    else (q.1, q.2 / m + 1, m)

/-- One row; `sk` says which words are left out. Sum, error, the smallest denominator. -/
def rVal (p : Pl) (pole : Bool) (sk : ℕ → Bool) (jc P : ℤ) : ℕ → List V4 → V4 × ℕ × ℕ
  | _, [] => (V4.z, 0, p.R)
  | m, w :: l =>
    let r := rVal p pole sk jc P (m + 1) l
    if sk m then r else
      let q := wVal p pole jc (m - P) w
      (q.1.add r.1, q.2.1 + r.2.1, min q.2.2 r.2.2)

/-- All rows: exponents j − c + (m − P) n. -/
def nVal (p : Pl) (pole : Bool) (sk : ℕ → ℕ → Bool) (c P : ℤ) : ℕ → List Row → V4 × ℕ × Bool
  | _, [] => (V4.z, 0, true)
  | j, r :: l =>
    let s := nVal p pole sk c P (j + 1) l
    let q := rVal p pole (sk j) (j - c) P 0 r.F
    (q.1.add s.1, q.2.1 + p.R * r.e / q.2.2 + 1 + s.2.1, s.2.2 && Nat.blt 0 q.2.2 && Nat.ble (j + 1) r.F.length)

def Nm.val (p : Pl) (pole : Bool) (sk : ℕ → ℕ → Bool) (c P : ℤ) (f : Nm) : Sc :=
  let s := nVal p pole sk c P 0 f.rs
  ⟨row1 s.1 (s.2.1 + f.ep), f.g && s.2.2⟩

/-- One word and its error. -/
def word (rs : List Row) (j m : ℕ) : V4 × ℕ :=
  let r := rget rs j
  (match r.F.drop m with
    | [] => V4.z
    | w :: _ => w, r.e)

/-- Multiplied by ν if `pole`. -/
def Sc.nu (pole : Bool) (s : Sc) : Sc :=
  if pole then let w := s.r.w0; ⟨row1 ⟨0, w.a, w.b, w.c⟩ (s.r.e + w.d.natAbs), s.g⟩ else s

/-! ### Not zero -/

def V4.at8 (w : V4) (i : ℤ) : ℤ := 512 * w.a + i * (64 * w.b + i * (8 * w.c + i * w.d))
def V4.big (w : V4) (e : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.blt (512 * e + 32 * (w.b.natAbs + 2 * w.c.natAbs + 3 * w.d.natAbs))
      (w.at8 ((k : ℤ) - 8)).natAbs && w.big e k
def Sc.ne (s : Sc) : Bool := s.g && s.r.w0.big s.r.e 17

end FHTZeros.TM
