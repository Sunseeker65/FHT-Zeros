import FHTZeros.Rows

/-!
# The program: scalars, series at the bang, Chebyshev sums far out

Only the computation. What the results mean is proved in the following modules.
All numbers are integers, in units of 1/`dD`. The place is n = (N0 + Wν)/R with |ν| ≤ 1.
The rate of the exponentials is 5/2: time is measured in units of 5/4.

The hot functions work on whole rows, or on all rows at once: one product of two numbers with some
hundred thousand digits is a product of two series. They are written with `Nat.add`, `Nat.mul`, …, because
the kernel computes these directly.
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
  | k + 1 => (Sc.int 1).add (((y.mul (cosH y k)).dvn ((21 - 2 * k) * (22 - 2 * k))).sm (-1))

def Sc.dbl (c : Sc) : Sc := ((c.mul c).sm 2).add (Sc.int (-1))
def Pl.co (p : Pl) : Sc :=
  let x := p.x4
  let h := cosH (x.mul x) 11
  (h.add (Sc.of V4.z 1)).dbl.dbl

/-! ### Series at the bang -/

def jJ : ℕ := 40
/-- The rows of a product that are computed; the last ones only go into the error. -/
def jM : ℕ := 48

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

/-- Σ (n_j + e_j) -/
def szR : List Row → ℕ
  | [] => 0
  | r :: l => Nat.add (Nat.add r.n r.e) (szR l)

/-- k rows in one number, each one made ≥ 0. -/
def pkQ (o : ℕ) : ℕ → List Row → ℕ
  | 0, _ => 0
  | k + 1, [] => Nat.add o (Nat.shiftLeft (pkQ o k []) (sM jM))
  | k + 1, r :: l => Nat.add (Int.toNat (Int.add r.P (Int.ofNat o))) (Nat.shiftLeft (pkQ o k l) (sM jM))
/-- The norms, the errors in one number. -/
def pkn : List Row → ℕ
  | [] => 0
  | r :: l => Nat.add r.n (Nat.shiftLeft (pkn l) lB)
def pke : List Row → ℕ
  | [] => 0
  | r :: l => Nat.add r.e (Nat.shiftLeft (pke l) lB)
/-- 1 + z + z² + …, k terms, z = 2^(`sM` `jM`) -/
def onZ (k : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul (sM jM) k)) 1) (Nat.sub (Nat.pow 2 (sM jM)) 1)
/-- The rows r, r + 1, … of a product, W: the rows, E: the errors. -/
def mulW : ℕ → ℕ → ℕ → ℕ → List Row
  | 0, _, _, _ => []
  | k + 1, r, W, E => mkN (Nat.add r 1) (lo (sM (Nat.add r 1)) W) (lo lB E) ::
      mulW k (Nat.add r 1) (Nat.shiftRight W (sM jM)) (Nat.shiftRight E lB)
/-- All rows of the product of two series. -/
def mulQ (F H : ℕ) : ℕ :=
  let O := Nat.mul (off jM) (onZ jJ)
  Nat.sub (Nat.add (Nat.add (Nat.mul F H) (Nat.mul O O)) (Nat.add (Nat.mul (off jM) (onZ jM))
    (Nat.pow 2 (Nat.mul (sM jM) (Nat.mul 2 jJ))))) (Nat.mul O (Nat.add F H))
def mulE (nf ef nh eh : ℕ) : ℕ := Nat.add (Nat.mul nf eh) (Nat.mul ef (Nat.add nh eh))
/-- Σ_{i+k ≥ `jM`} |f_i| |h_k| -/
def tlQ (f h : ℕ) : ℕ := Nat.mod (Nat.shiftRight (Nat.mul f h) (Nat.mul lB jM)) (Nat.sub bB 1)

def Nm.mul (f h : Nm) : Nm :=
  let nf := pkn f.rs
  let ef := pke f.rs
  let nh := pkn h.rs
  let eh := pke h.rs
  let sf := szR f.rs
  let sh := szR h.rs
  let l := mulW jM 0 (mulQ (pkQ (off jM) jJ f.rs) (pkQ (off jM) jJ h.rs)) (mulE nf ef nh eh)
  ⟨l.take jJ, Nat.add (Nat.add (Nat.div (Nat.add (Nat.add (tlQ (Nat.add nf ef) (Nat.add nh eh)) (Nat.mul sf h.ep))
      (Nat.mul f.ep (Nat.add sh h.ep))) dD) 1) (szR (l.drop jJ)),
    f.g && h.g && Nat.blt (Nat.mul (Nat.add sf 1) (Nat.add sh 1)) hH⟩

def scR (s : Row) : ℕ → List Row → List Row
  | _, [] => []
  | j, r :: l => mkR (j + 1) (s.P * r.P) (erm s r) :: scR s (j + 1) l
def scB (s : Row) : List Row → Bool
  | [] => true
  | r :: l => Nat.blt (s.n * r.n) hH && scB s l
def Nm.sc (s : Sc) (f : Nm) : Nm :=
  ⟨scR s.r 0 f.rs, (s.r.n + s.r.e) * f.ep / dD + 1, s.g && f.g && scB s.r f.rs⟩

def zrs : ℕ → List V4 → List V4
  | 0, l => l
  | k + 1, l => V4.z :: zrs k l

def mkF (l : List V4) (e : ℕ) : Row := ⟨pkL l, l, nL l, e⟩

/-- `dD` R/(A + Bν) for A > B ≥ 0: the even words, minus the odd words -/
def rcE (R A B : ℕ) : ℕ × ℕ :=
  let a0 := Nat.div (Nat.mul dD R) A
  let a1 := Nat.div (Nat.mul a0 B) A
  let a2 := Nat.div (Nat.mul a1 B) A
  let a3 := Nat.div (Nat.mul a2 B) A
  (Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB)), Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a3 (Nat.mul 2 lB))) lB)
/-- The words of T, each one multiplied by its R/(A + Bν): positive and negative part. -/
def prS (R N0 W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _ => (0, 0)
  | k + 1, A, B, T =>
    let r := rcE R A B
    let w := lo (sM 1) T
    let s := prS R N0 W k (Nat.add A N0) (Nat.add B W) (Nat.shiftRight T (sM 1))
    (Nat.add (Nat.add (Nat.mul w r.1) (Nat.mul off1 r.2)) (Nat.shiftLeft s.1 (sM 1)),
     Nat.add (Nat.add (Nat.mul w r.2) (Nat.mul off1 r.1)) (Nat.shiftLeft s.2 (sM 1)))
/-- The error of the numbers `rcE` in a row. -/
def prE (R N0 W jd : ℕ) : ℕ :=
  let A := Nat.add R N0
  Nat.add 12 (Nat.div (Nat.mul dD (Nat.pow W 4)) (Nat.mul (Nat.mul (Nat.pow A 3) (Nat.sub A W)) jd))
def Row.shf (d : ℕ) (r : Row) : Row := ⟨Int.mul r.P (Int.ofNat (Nat.pow bB7 d)), zrs d r.F, r.n, r.e⟩
/-- Row j of ∫ s^(d−1+dn) f. -/
def prRow (R N0 W d j : ℕ) (r : Row) : Row :=
  let jd := Nat.add j d
  let j1 := Nat.add j 1
  let q := prS R N0 W j1 (Nat.add (Nat.mul jd R) (Nat.mul d N0)) (Nat.mul d W) (Int.toNat (Int.add r.P (Int.ofNat (off j1))))
  (mkN j1 (lo (sM j1) (Nat.sub (Nat.add q.1 (off j1)) q.2))
    (Nat.add (Nat.mul r.n (prE R N0 W jd)) (Nat.mul r.e (Nat.add (Nat.div dD jd) 1)))).shf d
def prR (R N0 W d : ℕ) : ℕ → List Row → List Row
  | _, [] => []
  | j, r :: l => prRow R N0 W d j r :: prR R N0 W d (Nat.add j 1) l

def zrR : ℕ → List Row → List Row
  | 0, l => l
  | k + 1, l => Row.zero :: zrR k l

/-- ∫₀^s y^(d−1) (y^n)^d f(y) dy -/
def Nm.pr (p : Pl) (d : ℕ) (f : Nm) : Nm :=
  let l := prR p.R p.N0.toNat p.W.toNat d 0 f.rs
  ⟨zrR d (l.take (jJ - d)), f.ep + szR (l.drop (jJ - d)), f.g && Nat.blt 0 d && Nat.blt 0 p.R &&
    Nat.ble (Nat.mul 2 p.W.toNat) (Nat.add p.R p.N0.toNat) && decide (0 ≤ p.W) && decide (0 ≤ p.N0) && Nat.blt (Nat.mul (szR f.rs) (Nat.mul 4 dD)) hH⟩

def sumW : List V4 → V4
  | [] => V4.z
  | w :: l => w.add (sumW l)
def sumR : List Row → V4 × ℕ
  | [] => (V4.z, 0)
  | r :: l => let s := sumR l; ((sumW r.F).add s.1, r.e + s.2)

/-- The value at s = 1. -/
def Nm.at1 (f : Nm) : Sc := let s := sumR f.rs; ⟨row1 s.1 (s.2 + f.ep), f.g⟩

/-- e^(±5s/2) -/
def expR (sg : ℤ) : ℕ → ℕ → ℤ → ℕ → List Row
  | 0, _, _, _ => []
  | k + 1, j, a, b => row1 ⟨a * dD / b, 0, 0, 0⟩ 1 :: expR sg k (j + 1) (a * sg * 5) (b * (2 * (j + 1)))
def Nm.exp (sg : ℤ) : Nm := ⟨expR sg jJ 0 1 1, 1, true⟩

/-! ### Chebyshev sums far out -/

def nN : ℕ := 40

/-- s^κ φ, φ a symmetric Laurent polynomial in z, 1/s = (2 + z + 1/z)/4. -/
structure Fm where
  r : Row
  g : Bool

def Fm.add (f h : Fm) : Fm := ⟨f.r.add h.r, f.g && h.g⟩
def Fm.sm (k : ℤ) (f : Fm) : Fm := ⟨f.r.sm k, f.g⟩

/-- The product is rounded as a whole, the words that do not fit go into the error. -/
def Fm.mul (f h : Fm) : Fm :=
  let M := 4 * nN - 3
  let L := 2 * nN - 1
  let q := mkR M (Int.mul f.r.P h.r.P) (erm f.r h.r)
  let U := Int.toNat (Int.add q.P (Int.ofNat (Nat.mul hD (Nat.mul m4 (onM M)))))
  let V := lo (sM L) (Nat.shiftRight U (sM (nN - 1)))
  let I := Nat.mul m4 (onM L)
  let n := absS hD lHD V I
  ⟨⟨Int.subNatNat V (Nat.mul hD I), (q.F.drop (nN - 1)).take L, n, Nat.add q.e (Nat.sub q.n n)⟩,
    f.g && h.g && (Nat.blt (Nat.mul f.r.n h.r.n) hH && Nat.blt q.n hD)⟩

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

/-- The sum of the sizes of the digits, each one made ≥ 0 by `hH`. -/
def nr (M N : ℕ) : ℕ := absS hH lHH (lo (sM M) N) (Nat.mul (Nat.add m4 m3) (onM M))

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
def Pl.rate (p : Pl) : Af := ⟨5 * (p.R / 2 : ℕ), 0⟩
def Pl.ev (p : Pl) : Bool := Nat.beq (2 * (p.R / 2)) p.R

def Af.neg (q : Af) : Af := ⟨-q.a, -q.b⟩

/-- The norm of ∫ e^(−5(x−s)/2) (x/s)^m dx is `tcN` m / 5^(m+1). -/
def tcN : ℕ → ℕ
  | 0 => 2
  | m + 1 => 2 * (5 ^ (m + 1) + (m + 1) * tcN m)

def mkA (A : List V4) (e : ℕ) (g : Bool) : Fm := ⟨mkF (symL A) e, g⟩

/-- f' = (5/2) f − s^n g with e^(−5s/2) f → 0, f = s^κ φ, κ = ka n + kb ≤ m. -/
def Fm.tl (p : Pl) (ka kb : ℕ) (A : List V4) (G : Fm) : Fm :=
  let m := (ka * (p.N0 + p.W.natAbs) + kb * p.R + p.R - 1).toNat / p.R
  let r := resid p.R p.rate (p.k ka kb).neg 0 1 A G.r
  mkA A (r.1 * tcN m / 5 ^ (m + 1) + 1) (G.g && r.2 && p.ev &&
    decide (ka * p.N0 + ka * p.W.natAbs + kb * p.R ≤ m * p.R))

/-- The difference to the start value. -/
def dst (A : List V4) (f1 : Sc) : ℕ := ((sumW (symL A)).add (f1.r.w0.sm (-1))).n + f1.r.e

/-- f' = s^n g − (5/2) f, f(1) = f1. -/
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
def Fm.one : Fm :=
  mkA (⟨9223372036854775808, 0, 0, 0⟩ :: List.replicate (nN - 1) V4.z) 0 true

/-! ### The finite part of the words -/

/-- `dD` R/(a + bν) for a > b, or with `pole` ν `dD` R/(a + bν): the words with an even place, minus the
words with an odd place; the error; a − b. -/
def vE (pole : Bool) (R a b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a0 := Nat.div (Nat.mul dD R) a
  let a1 := Nat.div (Nat.mul a0 b) a
  let a2 := Nat.div (Nat.mul a1 b) a
  let D := Nat.sub a b
  match pole with
  | true => (Nat.shiftLeft (Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB))) lB, Nat.shiftLeft a1 (Nat.mul 2 lB),
      Nat.add 12 (Nat.div (Nat.mul (Nat.add a2 4) b) D), D)
  | false =>
    let a3 := Nat.div (Nat.mul a2 b) a
    (Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB)), Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a3 (Nat.mul 2 lB))) lB,
      Nat.add 12 (Nat.div (Nat.mul (Nat.add a3 4) b) D), D)

/-- The same for integers A, B: positive part, negative part, error, a lower bound for |A + Bν|. -/
def vR (pole : Bool) (R : ℕ) (A B : ℤ) : ℕ × ℕ × ℕ × ℕ :=
  match pole && Nat.beq A.natAbs 0 with
  | true =>
    let c := Nat.div (Nat.mul dD R) B.natAbs
    match B with
    | Int.ofNat _ => (c, 0, 1, B.natAbs)
    | Int.negSucc _ => (0, c, 1, B.natAbs)
  | false =>
    let q := vE pole R A.natAbs B.natAbs
    match A, B with
    | Int.ofNat _, Int.ofNat _ => q
    | Int.ofNat _, Int.negSucc _ => (Nat.add q.1 q.2.1, 0, q.2.2)
    | Int.negSucc _, Int.ofNat _ => (0, Nat.add q.1 q.2.1, q.2.2)
    | Int.negSucc _, Int.negSucc _ => (q.2.1, q.1, q.2.2)

/-- One row; `sk` says which words are left out. Positive part, negative part, the sum of the errors, the sum
of the bounds `dD` R/|A + Bν|, all bounds are > 0. -/
def rVal (pole : Bool) (sk : ℕ → Bool) (R : ℕ) (N0 W : ℤ) : ℕ → ℕ → ℤ → ℤ → ℕ → ℕ × ℕ × ℕ × ℕ × Bool
  | 0, _, _, _, _ => (0, 0, 0, 0, true)
  | k + 1, m, A, B, T =>
    let r := rVal pole sk R N0 W k (Nat.add m 1) (Int.add A N0) (Int.add B W) (Nat.shiftRight T (sM 1))
    match sk m with
    | true => r
    | false =>
      let q := vR pole R A B
      let w := lo (sM 1) T
      (Nat.add (Nat.add (Nat.mul w q.1) (Nat.mul off1 q.2.1)) r.1,
        Nat.add (Nat.add (Nat.mul w q.2.1) (Nat.mul off1 q.1)) r.2.1, Nat.add q.2.2.1 r.2.2.1,
        Nat.add (Nat.add (Nat.div (Nat.mul dD R) q.2.2.2) 1) r.2.2.2.1, and (Nat.blt 0 q.2.2.2) r.2.2.2.2)

/-- All rows: exponents j − c + (m − P) n, A = (j − c) R. -/
def nVal (p : Pl) (pole : Bool) (sk : ℕ → ℕ → Bool) (P : ℤ) : ℕ → ℤ → List Row → ℕ × ℕ × ℕ × ℕ × Bool
  | _, _, [] => (0, 0, 0, 0, true)
  | j, A, r :: l =>
    let j1 := Nat.add j 1
    let s := nVal p pole sk P j1 (Int.add A (Int.ofNat p.R)) l
    let q := rVal pole (sk j) p.R p.N0 p.W j1 0 (Int.sub A (Int.mul P p.N0)) (Int.neg (Int.mul P p.W))
      (Int.toNat (Int.add r.P (Int.ofNat (off j1))))
    (Nat.add q.1 s.1, Nat.add q.2.1 s.2.1,
      Nat.add (Nat.add (Nat.mul r.n q.2.2.1) (Nat.mul r.e q.2.2.2.1)) s.2.2.1,
      Nat.add (Nat.mul r.n (Nat.add q.2.2.2.1 1)) s.2.2.2.1, and q.2.2.2.2 s.2.2.2.2)

def Nm.val (p : Pl) (pole : Bool) (sk : ℕ → ℕ → Bool) (c P : ℤ) (f : Nm) : Sc :=
  let s := nVal p pole sk P 0 (Int.neg (Int.mul c (Int.ofNat p.R))) f.rs
  ⟨mkR 1 (Int.subNatNat s.1 s.2.1) (Nat.add s.2.2.1 (Nat.mul dD f.ep)),
    f.g && s.2.2.2.2 && Nat.blt (Nat.mul 4 s.2.2.2.1) hH⟩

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
