import FHTZeros.Definitions

/-!
# Fast exact arithmetic for polynomials with integer coefficients

A row is a list of words; a word is a polynomial a + bν + cν² + dν³ with integer coefficients, in
units of 1/`dD`. The place in the list is the power of a second variable x. Rows are multiplied by
one multiplication of large integers: the row is evaluated at x = `bB`⁷, ν = `bB`, and the
coefficients of the product are read off as digits (`mkS`). `mkS_ok` says that nothing is lost but
the rounding, for every size function on every commutative ring. So one `decide +kernel` can check
a computation with thousands of coefficients, without any axiom.
-/

namespace FHTZeros.TM
set_option linter.unusedVariables false

/-! ### The computation -/

def dD : ℕ := 18446744073709551616
def bB : ℕ := 6277101735386680763835789423207666416102355444464034512896
def hH : ℕ := 3138550867693340381917894711603833208051177722232017256448
def hD : ℕ := 170141183460469231731687303715884105728
def bB7 : ℕ := Nat.pow bB 7

theorem bB7_eq : bB7 = bB ^ 7 := rfl

structure V4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

structure V7 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def V4.n (v : V4) : ℕ := v.a.natAbs + v.b.natAbs + v.c.natAbs + v.d.natAbs

def pk4 (v : V4) : ℤ := v.a + (bB : ℤ) * (v.b + (bB : ℤ) * (v.c + (bB : ℤ) * v.d))

def pkL : List V4 → ℤ
  | [] => 0
  | v :: l => pk4 v + (bB7 : ℤ) * pkL l

/-- A row: packed, as a list, a bound for the sum of the coefficients, the error. -/
structure Row where
  P : ℤ
  F : List V4
  n : ℕ
  e : ℕ

def off1 : ℕ := hH + bB * (hH + bB * (hH + bB * (hH + bB * (hH + bB * (hH + bB * hH)))))

def off : ℕ → ℕ
  | 0 => 0
  | k + 1 => off1 + bB7 * off k

def dg (w : ℕ) : ℤ := Int.subNatNat (w % bB / dD) hD
def da (w : ℕ) : ℕ := (Int.subNatNat (w % bB) hH).natAbs

/-- The words, the sum of their coefficients, the sum of what is cut off, from the digits. -/
def dec : ℕ → ℕ → List V4 × ℕ × ℕ
  | 0, _ => ([], 0, 0)
  | k + 1, N =>
    let w := N % bB7
    let w1 := w / bB
    let w2 := w1 / bB
    let w3 := w2 / bB
    let w4 := w3 / bB
    let w5 := w4 / bB
    let w6 := w5 / bB
    let v : V4 := ⟨dg w, dg w1, dg w2, dg w3⟩
    let r := dec k (N / bB7)
    (v :: r.1, v.n + r.2.1, da w4 + da w5 + da w6 + r.2.2)

/-- A row from a packed product with error e in units of 1/`dD`². -/
def mkS (M : ℕ) (N : ℤ) (e : ℕ) : Row :=
  let r := dec M (N + (off M : ℕ)).toNat
  ⟨pkL r.1, r.1, r.2.1, (r.2.2 + 4 * M * dD + e) / dD + 1⟩

/-! ### Evaluation in a ring -/

section
variable {A : Type*} [CommRing A] (x v : A)

def ev4 (w : V4) : A := (w.a : A) + v * ((w.b : A) + v * ((w.c : A) + v * (w.d : A)))
def ev7 (w : V7) : A := (w.a : A) + v * ((w.b : A) + v * ((w.c : A) + v * ((w.d : A) +
  v * ((w.e : A) + v * ((w.f : A) + v * (w.g : A))))))

def eL : List V4 → A
  | [] => 0
  | w :: l => ev4 v w + x * eL l

def eL7 : List V7 → A
  | [] => 0
  | w :: l => ev7 v w + x * eL7 l

def V7.add (p q : V7) : V7 :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d, p.e + q.e, p.f + q.f, p.g + q.g⟩
def V4.mul (p q : V4) : V7 :=
  ⟨p.a * q.a, p.a * q.b + p.b * q.a, p.a * q.c + p.b * q.b + p.c * q.a,
    p.a * q.d + p.b * q.c + p.c * q.b + p.d * q.a, p.b * q.d + p.c * q.c + p.d * q.b,
    p.c * q.d + p.d * q.c, p.d * q.d⟩
def V7.z : V7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
def V7.n (w : V7) : ℕ := w.a.natAbs + w.b.natAbs + w.c.natAbs + w.d.natAbs + w.e.natAbs +
  w.f.natAbs + w.g.natAbs

theorem ev7_add (p q : V7) : ev7 v (p.add q) = ev7 v p + ev7 v q := by
  unfold ev7 V7.add
  push_cast
  ring

theorem ev7_mul (p q : V4) : ev7 v (p.mul q) = ev4 v p * ev4 v q := by
  unfold ev7 ev4 V4.mul
  push_cast
  ring

theorem ev7_z : ev7 v V7.z = 0 := by simp [ev7, V7.z]

theorem V7.n_add (p q : V7) : (p.add q).n ≤ p.n + q.n := by
  unfold V7.n V7.add
  dsimp only
  have h1 := Int.natAbs_add_le p.a q.a
  have h2 := Int.natAbs_add_le p.b q.b
  have h3 := Int.natAbs_add_le p.c q.c
  have h4 := Int.natAbs_add_le p.d q.d
  have h5 := Int.natAbs_add_le p.e q.e
  have h6 := Int.natAbs_add_le p.f q.f
  have h7 := Int.natAbs_add_le p.g q.g
  linarith

theorem V4.n_mul (p q : V4) : (p.mul q).n ≤ p.n * q.n := by
  have t2 : ∀ a b : ℤ, (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le
  unfold V7.n V4.mul V4.n
  dsimp only
  have h1 := t2 (p.a * q.b) (p.b * q.a)
  have h2 := t2 (p.a * q.c + p.b * q.b) (p.c * q.a)
  have h3 := t2 (p.a * q.c) (p.b * q.b)
  have h4 := t2 (p.a * q.d + p.b * q.c + p.c * q.b) (p.d * q.a)
  have h5 := t2 (p.a * q.d + p.b * q.c) (p.c * q.b)
  have h6 := t2 (p.a * q.d) (p.b * q.c)
  have h7 := t2 (p.b * q.d + p.c * q.c) (p.d * q.b)
  have h8 := t2 (p.b * q.d) (p.c * q.c)
  have h9 := t2 (p.c * q.d) (p.d * q.c)
  simp only [Int.natAbs_mul] at *
  nlinarith

def ad7 : List V7 → List V7 → List V7
  | [], l => l
  | p :: k, [] => p :: k
  | p :: k, q :: l => p.add q :: ad7 k l

def cvL : List V4 → List V4 → List V7
  | [], _ => []
  | p :: k, l => ad7 (l.map p.mul) (V7.z :: cvL k l)

def nL (l : List V4) : ℕ := (l.map V4.n).sum
def nL7 (l : List V7) : ℕ := (l.map V7.n).sum

theorem eL7_ad : ∀ k l : List V7, eL7 x v (ad7 k l) = eL7 x v k + eL7 x v l
  | [], l => by simp [ad7, eL7]
  | p :: k, [] => by simp [ad7, eL7]
  | p :: k, q :: l => by
      simp only [ad7, eL7, ev7_add, eL7_ad k l]
      ring

theorem nL7_ad : ∀ k l : List V7, nL7 (ad7 k l) ≤ nL7 k + nL7 l
  | [], l => by simp [ad7, nL7]
  | p :: k, [] => by simp [ad7, nL7]
  | p :: k, q :: l => by
      have h := nL7_ad k l
      have i := V7.n_add p q
      simp only [ad7, nL7, List.map_cons, List.sum_cons] at *
      omega

theorem len_ad : ∀ k l : List V7, (ad7 k l).length = max k.length l.length
  | [], l => by simp [ad7]
  | p :: k, [] => by simp [ad7]
  | p :: k, q :: l => by
      simp only [ad7, List.length_cons, len_ad k l]
      omega

theorem eL7_map (p : V4) : ∀ l : List V4, eL7 x v (l.map p.mul) = ev4 v p * eL x v l
  | [] => by simp [eL7, eL]
  | q :: l => by
      simp only [List.map_cons, eL7, eL, ev7_mul, eL7_map p l]
      ring

theorem nL7_map (p : V4) : ∀ l : List V4, nL7 (l.map p.mul) ≤ p.n * nL l
  | [] => by simp [nL7, nL]
  | q :: l => by
      have h := nL7_map p l
      have i := V4.n_mul p q
      simp only [nL7, nL, List.map_cons, List.sum_cons, mul_add] at *
      omega

theorem eL7_cv : ∀ k l : List V4, eL7 x v (cvL k l) = eL x v k * eL x v l
  | [], l => by simp [cvL, eL7, eL]
  | p :: k, l => by
      simp only [cvL, eL7_ad, eL7_map, eL7, eL, ev7_z, eL7_cv k l]
      ring

theorem nL7_cv : ∀ k l : List V4, nL7 (cvL k l) ≤ nL k * nL l
  | [], l => by simp [cvL, nL7]
  | p :: k, l => by
      have h := nL7_cv k l
      have i := nL7_map p l
      have j := nL7_ad (l.map p.mul) (V7.z :: cvL k l)
      have z : V7.n V7.z = 0 := rfl
      simp only [cvL]
      simp only [nL7, nL, List.map_cons, List.sum_cons, add_mul, z] at *
      omega

theorem len_cv : ∀ k l : List V4, (cvL k l).length ≤ k.length + l.length
  | [], l => by simp [cvL]
  | p :: k, l => by
      have h := len_cv k l
      simp only [cvL, len_ad, List.length_map, List.length_cons]
      omega

theorem len_cv' (k l : List V4) (a b : ℕ) (hk : k.length ≤ a + 1) (hl : l.length ≤ b + 1) :
    (cvL k l).length ≤ a + b + 1 := by
  induction k generalizing a with
  | nil => simp [cvL]
  | cons p k ih =>
    simp only [cvL, len_ad, List.length_map, List.length_cons]
    cases k with
    | nil =>
      simp only [cvL, List.length_nil]
      omega
    | cons q k =>
      have : 1 ≤ a := by
        simp only [List.length_cons] at hk
        omega
      have h := ih (a - 1) (by simp only [List.length_cons] at hk ⊢; omega)
      omega
end

/-! ### The digits -/

theorem pk4_ev (w : V4) : pk4 w = ev4 (bB : ℤ) w := by simp [pk4, ev4]

theorem pkL_ev : ∀ l : List V4, pkL l = eL (bB7 : ℤ) (bB : ℤ) l
  | [] => rfl
  | w :: l => by simp only [pkL, eL, pk4_ev, pkL_ev l]

theorem digit {w : ℕ} {d r : ℤ} (h : (w : ℤ) = d + (bB : ℤ) * r) (h0 : 0 ≤ d) (h1 : d < (bB : ℤ)) :
    ((w % bB : ℕ) : ℤ) = d ∧ ((w / bB : ℕ) : ℤ) = r := by
  have b0 : (0 : ℤ) < (bB : ℤ) := by unfold bB; norm_num
  constructor
  · rw [Int.natCast_mod, h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  · rw [Int.natCast_div, h, Int.add_mul_ediv_left _ _ b0.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem hH_eq : (hH : ℤ) = (dD : ℤ) * (hD : ℤ) := by unfold hH dD hD; norm_num
theorem bB_eq : (bB : ℤ) = 2 * (hH : ℤ) := by unfold hH bB; norm_num

theorem dg_eq {w : ℕ} {h : ℤ} (e : ((w % bB : ℕ) : ℤ) = h + hH) : dg w = h / (dD : ℤ) := by
  have d0 : (dD : ℤ) ≠ 0 := by unfold dD; norm_num
  unfold dg
  rw [Int.subNatNat_eq_coe, Int.natCast_div, e, hH_eq, Int.add_mul_ediv_left _ _ d0]
  ring

theorem da_eq {w : ℕ} {h : ℤ} (e : ((w % bB : ℕ) : ℤ) = h + hH) : da w = h.natAbs := by
  unfold da
  rw [Int.subNatNat_eq_coe, e, add_sub_cancel_right]

def V7.dv (h : V7) : V4 :=
  ⟨h.a / (dD : ℤ), h.b / (dD : ℤ), h.c / (dD : ℤ), h.d / (dD : ℤ)⟩

/-- What `dec` returns, in terms of the exact coefficients. -/
def cut : ℕ → List V7 → List V4
  | 0, _ => []
  | k + 1, [] => V7.z.dv :: cut k []
  | k + 1, h :: l => h.dv :: cut k l

def lost (l : List V7) : ℕ := (l.map fun h => h.e.natAbs + h.f.natAbs + h.g.natAbs).sum

theorem word_raw (h : V7) (hn : h.n < hH) (r : ℤ) (N : ℕ)
    (e : (N : ℤ) = ev7 (bB : ℤ) h + off1 + (bB7 : ℤ) * r) :
    ((N / bB7 : ℕ) : ℤ) = r ∧
    ((N % bB7 % bB : ℕ) : ℤ) = h.a + hH ∧ ((N % bB7 / bB % bB : ℕ) : ℤ) = h.b + hH ∧
    ((N % bB7 / bB / bB % bB : ℕ) : ℤ) = h.c + hH ∧ ((N % bB7 / bB / bB / bB % bB : ℕ) : ℤ) = h.d + hH ∧
    ((N % bB7 / bB / bB / bB / bB % bB : ℕ) : ℤ) = h.e + hH ∧
    ((N % bB7 / bB / bB / bB / bB / bB % bB : ℕ) : ℤ) = h.f + hH ∧
    ((N % bB7 / bB / bB / bB / bB / bB / bB % bB : ℕ) : ℤ) = h.g + hH := by
  unfold V7.n at hn
  have B2 := bB_eq
  have b0 : (0 : ℤ) < (bB : ℤ) := by unfold bB; norm_num
  have ba : 0 ≤ h.a + hH ∧ h.a + hH < bB := by omega
  have bb : 0 ≤ h.b + hH ∧ h.b + hH < bB := by omega
  have bc : 0 ≤ h.c + hH ∧ h.c + hH < bB := by omega
  have bd : 0 ≤ h.d + hH ∧ h.d + hH < bB := by omega
  have be : 0 ≤ h.e + hH ∧ h.e + hH < bB := by omega
  have bf : 0 ≤ h.f + hH ∧ h.f + hH < bB := by omega
  have bg : 0 ≤ h.g + hH ∧ h.g + hH < bB := by omega
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = (h.a + hH) + bB * ((h.b + hH) + bB * ((h.c + hH) + bB * ((h.d + hH) +
    bB * ((h.e + hH) + bB * ((h.f + hH) + bB * (h.g + hH)))))) := ⟨_, rfl⟩
  have e' : (N : ℤ) = W + (bB7 : ℤ) * r := by
    rw [e, hW]
    unfold ev7 off1
    push_cast
    ring
  have step : ∀ d X : ℤ, ∀ C : ℤ, 0 ≤ d → d < bB → 0 ≤ X → X < C → 0 ≤ d + bB * X ∧ d + bB * X < bB * C := by
    intro d X C d0 d1 X0 X1
    constructor
    · positivity
    · have : (bB : ℤ) * X + bB ≤ bB * C := by
        have := mul_le_mul_of_nonneg_left (by omega : X + 1 ≤ C) b0.le
        linarith
      linarith
  have s6 := step _ _ _ bf.1 bf.2 bg.1 bg.2
  have s5 := step _ _ _ be.1 be.2 s6.1 s6.2
  have s4 := step _ _ _ bd.1 bd.2 s5.1 s5.2
  have s3 := step _ _ _ bc.1 bc.2 s4.1 s4.2
  have s2 := step _ _ _ bb.1 bb.2 s3.1 s3.2
  have s1 := step _ _ _ ba.1 ba.2 s2.1 s2.2
  have W0 : 0 ≤ W := by rw [hW]; exact s1.1
  have W1 : W < (bB7 : ℤ) := by
    rw [hW]
    refine s1.2.trans_eq ?_
    rw [bB7_eq]
    push_cast
    ring
  have b7 : (bB7 : ℤ) ≠ 0 := by
    rw [bB7_eq]
    unfold bB
    norm_num
  have q1 : ((N % bB7 : ℕ) : ℤ) = W := by
    rw [Int.natCast_mod, e', Int.add_mul_emod_self_left, Int.emod_eq_of_lt W0 W1]
  have q2 : ((N / bB7 : ℕ) : ℤ) = r := by
    rw [Int.natCast_div, e', Int.add_mul_ediv_left _ _ b7, Int.ediv_eq_zero_of_lt W0 W1, zero_add]
  rw [hW] at q1
  obtain ⟨a1, a2⟩ := digit q1 ba.1 ba.2
  obtain ⟨b1, b2⟩ := digit a2 bb.1 bb.2
  obtain ⟨c1, c2⟩ := digit b2 bc.1 bc.2
  obtain ⟨d1, d2⟩ := digit c2 bd.1 bd.2
  obtain ⟨e1, e2⟩ := digit d2 be.1 be.2
  obtain ⟨f1, f2⟩ := digit e2 bf.1 bf.2
  have g1 : ((N % bB7 / bB / bB / bB / bB / bB / bB % bB : ℕ) : ℤ) = h.g + hH := by
    rw [Int.natCast_mod, f2, Int.emod_eq_of_lt bg.1 bg.2]
  exact ⟨q2, a1, b1, c1, d1, e1, f1, g1⟩

theorem word_ok (h : V7) (hn : h.n < hH) (r : ℤ) (N : ℕ)
    (e : (N : ℤ) = ev7 (bB : ℤ) h + off1 + (bB7 : ℤ) * r) :
    ((N / bB7 : ℕ) : ℤ) = r ∧
    dg (N % bB7) = h.a / (dD : ℤ) ∧ dg (N % bB7 / bB) = h.b / (dD : ℤ) ∧
    dg (N % bB7 / bB / bB) = h.c / (dD : ℤ) ∧ dg (N % bB7 / bB / bB / bB) = h.d / (dD : ℤ) ∧
    da (N % bB7 / bB / bB / bB / bB) = h.e.natAbs ∧
    da (N % bB7 / bB / bB / bB / bB / bB) = h.f.natAbs ∧
    da (N % bB7 / bB / bB / bB / bB / bB / bB) = h.g.natAbs := by
  obtain ⟨q2, a1, b1, c1, d1, e1, f1, g1⟩ := word_raw h hn r N e
  exact ⟨q2, dg_eq a1, dg_eq b1, dg_eq c1, dg_eq d1, da_eq e1, da_eq f1, da_eq g1⟩

theorem dec_ok : ∀ (M : ℕ) (l : List V7) (N : ℕ), l.length ≤ M → nL7 l < hH →
    (N : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ) →
    (dec M N).1 = cut M l ∧ (dec M N).2.1 = nL (cut M l) ∧ (dec M N).2.2 = lost l
  | 0, [], N, _, _, _ => ⟨rfl, rfl, rfl⟩
  | 0, h :: l, N, hl, _, _ => absurd hl (by simp)
  | M + 1, [], N, _, hn, e => by
      have w := word_ok V7.z (by unfold hH; decide) (off M : ℕ) N (by
        rw [e, ev7_z]
        simp only [eL7, off]
        push_cast
        ring)
      obtain ⟨r, a, b, c, d, f, g, i⟩ := w
      obtain ⟨j1, j2, j3⟩ := dec_ok M [] (N / bB7) (by simp) hn (by rw [r]; simp [eL7])
      simp only [dec, a, b, c, d, f, g, i, j1, j2, j3]
      exact ⟨rfl, rfl, rfl⟩
  | M + 1, h :: l, N, hl, hn, e => by
      have hn' : h.n + nL7 l < hH := by simpa [nL7] using hn
      have w := word_ok h (by omega) (eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)) N (by
        rw [e]
        simp only [eL7, off]
        push_cast
        ring)
      obtain ⟨r, a, b, c, d, f, g, i⟩ := w
      obtain ⟨j1, j2, j3⟩ := dec_ok M l (N / bB7) (by simpa using hl) (by omega) r
      simp only [dec, a, b, c, d, f, g, i, j1, j2, j3]
      refine ⟨rfl, rfl, ?_⟩
      simp [lost]

/-! ### Sizes -/

/-- A size on a ring in which x and v have size ≤ 1 and an integer k has size ≤ |k|. -/
structure Size {A : Type*} [CommRing A] (x v : A) (N : A → ℝ) : Prop where
  add : ∀ a b, N (a + b) ≤ N a + N b
  mul : ∀ a b, N (a * b) ≤ N a * N b
  nn : ∀ a, 0 ≤ N a
  int : ∀ k : ℤ, N (k : A) ≤ |(k : ℝ)|
  x1 : N x ≤ 1
  v1 : N v ≤ 1
  sc : ∀ a, (dD : ℝ) * N a ≤ N ((dD : A) * a)

variable {A : Type*} [CommRing A] {x v : A} {N : A → ℝ}

theorem Size.zero (s : Size x v N) : N 0 = 0 := by
  have h := s.int 0
  simp only [Int.cast_zero, abs_zero] at h
  exact le_antisymm h (s.nn _)

theorem Size.neg (s : Size x v N) (a : A) : N (-a) ≤ N a := by
  have h := s.mul ((-1 : ℤ) : A) a
  have i := s.int (-1)
  have j := mul_le_mul_of_nonneg_right i (s.nn a)
  push_cast at h i j
  rw [neg_one_mul] at h
  simp only [abs_neg, abs_one, one_mul] at j
  exact h.trans j

theorem Size.sub (s : Size x v N) (a b : A) : N (a - b) ≤ N a + N b := by
  rw [sub_eq_add_neg]
  exact (s.add _ _).trans (by linarith [s.neg b])

theorem Size.xm (s : Size x v N) (a : A) : N (x * a) ≤ N a :=
  (s.mul _ _).trans (mul_le_of_le_one_left (s.nn _) s.x1)

theorem Size.vm (s : Size x v N) (a : A) : N (v * a) ≤ N a :=
  (s.mul _ _).trans (mul_le_of_le_one_left (s.nn _) s.v1)

theorem Size.ev4 (s : Size x v N) (w : V4) : N (ev4 v w) ≤ (w.n : ℝ) := by
  have a1 := s.add (w.a : A) (v * ((w.b : A) + v * ((w.c : A) + v * (w.d : A))))
  have a2 := s.vm ((w.b : A) + v * ((w.c : A) + v * (w.d : A)))
  have a3 := s.add (w.b : A) (v * ((w.c : A) + v * (w.d : A)))
  have a4 := s.vm ((w.c : A) + v * (w.d : A))
  have a5 := s.add (w.c : A) (v * (w.d : A))
  have a6 := s.vm (w.d : A)
  have i1 := s.int w.a
  have i2 := s.int w.b
  have i3 := s.int w.c
  have i4 := s.int w.d
  unfold TM.ev4 V4.n
  push_cast [Nat.cast_natAbs]
  linarith

theorem Size.eL (s : Size x v N) : ∀ l : List V4, N (eL x v l) ≤ (nL l : ℝ)
  | [] => by simp [TM.eL, nL, s.zero]
  | w :: l => by
      have h := s.eL l
      have a := s.add (TM.ev4 v w) (x * TM.eL x v l)
      have b := s.xm (TM.eL x v l)
      have c := s.ev4 w
      simp only [TM.eL, nL, List.map_cons, List.sum_cons] at *
      rw [Nat.cast_add]
      linarith

theorem fl (k : ℤ) : |((k - (dD : ℤ) * (k / (dD : ℤ)) : ℤ) : ℝ)| ≤ (dD : ℝ) := by
  have d0 : (0 : ℤ) < (dD : ℤ) := by unfold dD; norm_num
  have a := Int.emod_nonneg k d0.ne'
  have b := Int.emod_lt_of_pos k d0
  have c : k - (dD : ℤ) * (k / (dD : ℤ)) = k % (dD : ℤ) := by rw [Int.emod_def]
  rw [c, abs_of_nonneg (by exact_mod_cast a)]
  exact_mod_cast b.le

theorem Size.dv (s : Size x v N) (h : V7) : N (ev7 v h - (dD : A) * TM.ev4 v h.dv) ≤
    4 * (dD : ℝ) + ((h.e.natAbs + h.f.natAbs + h.g.natAbs : ℕ) : ℝ) := by
  have e : ev7 v h - (dD : A) * TM.ev4 v h.dv =
      ((h.a - (dD : ℤ) * (h.a / (dD : ℤ)) : ℤ) : A) + v * (((h.b - (dD : ℤ) * (h.b / (dD : ℤ)) : ℤ) : A) +
      v * (((h.c - (dD : ℤ) * (h.c / (dD : ℤ)) : ℤ) : A) +
      v * (((h.d - (dD : ℤ) * (h.d / (dD : ℤ)) : ℤ) : A) +
      v * ((h.e : A) + v * ((h.f : A) + v * (h.g : A)))))) := by
    unfold ev7 TM.ev4 V7.dv
    push_cast
    ring
  rw [e]
  have k : ∀ (z : ℤ) (y : A) (p q : ℝ), |(z : ℝ)| ≤ p → N y ≤ q → N ((z : A) + v * y) ≤ p + q :=
    fun z y p q hz hy => (s.add _ _).trans (add_le_add ((s.int z).trans hz) ((s.vm y).trans hy))
  have r := k _ _ _ _ (fl h.a) (k _ _ _ _ (fl h.b) (k _ _ _ _ (fl h.c) (k _ _ _ _ (fl h.d)
    (k h.e _ _ _ le_rfl (k h.f (h.g : A) _ _ le_rfl (s.int h.g))))))
  refine r.trans (le_of_eq ?_)
  push_cast [Nat.cast_natAbs]
  ring

theorem Size.cut (s : Size x v N) : ∀ (M : ℕ) (l : List V7), l.length ≤ M →
    N (eL7 x v l - (dD : A) * TM.eL x v (cut M l)) ≤ 4 * M * (dD : ℝ) + (lost l : ℝ)
  | 0, [], _ => by simp [eL7, TM.cut, TM.eL, lost, s.zero]
  | 0, h :: l, hl => absurd hl (by simp)
  | M + 1, [], _ => by
      have h := s.cut M [] (by simp)
      have z : TM.ev4 v V7.z.dv = 0 := by simp [TM.ev4, V7.z, V7.dv]
      have e : eL7 x v [] - (dD : A) * TM.eL x v (TM.cut (M + 1) []) =
          x * (eL7 x v [] - (dD : A) * TM.eL x v (TM.cut M [])) := by
        simp only [TM.cut, TM.eL, z, eL7]
        ring
      rw [e]
      have d0 : (0 : ℝ) ≤ (dD : ℝ) := Nat.cast_nonneg _
      refine (s.xm _).trans (h.trans ?_)
      push_cast
      linarith
  | M + 1, h :: l, hl => by
      have i := s.cut M l (by simpa using hl)
      have j := s.dv h
      have e : eL7 x v (h :: l) - (dD : A) * TM.eL x v (TM.cut (M + 1) (h :: l)) =
          (ev7 v h - (dD : A) * TM.ev4 v h.dv) +
          x * (eL7 x v l - (dD : A) * TM.eL x v (TM.cut M l)) := by
        simp only [TM.cut, TM.eL, eL7]
        ring
      rw [e]
      refine (s.add _ _).trans ((add_le_add j ((s.xm _).trans i)).trans (le_of_eq ?_))
      simp only [lost, List.map_cons, List.sum_cons]
      push_cast
      ring

/-! ### Rows -/

/-- The parts of a row fit together, and it has at most M words. -/
structure Row.Ok (r : Row) (M : ℕ) : Prop where
  P : r.P = pkL r.F
  n : nL r.F ≤ r.n
  l : r.F.length ≤ M

/-- The row r stands for p, up to its error. -/
structure Row.Has {A : Type*} [CommRing A] (x v : A) (N : A → ℝ) (r : Row) (M : ℕ) (p : A) :
    Prop where
  ok : r.Ok M
  h : N (p - eL x v r.F) ≤ r.e

theorem len_cut : ∀ (M : ℕ) (l : List V7), (cut M l).length = M
  | 0, _ => rfl
  | M + 1, [] => by simp [cut, len_cut M]
  | M + 1, h :: l => by simp [cut, len_cut M]

/-- With the offset the packed number is ≥ 0. -/
theorem off_nn : ∀ M : ℕ, ∀ l : List V7, l.length ≤ M → nL7 l < hH →
    0 ≤ eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ) := by
  intro M
  induction M with
  | zero =>
    intro l hl hn
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]
    simp [eL7, off]
  | succ M ih =>
    intro l hl hn
    have key : ∀ (h : V7), h.n < hH → 0 ≤ ev7 (bB : ℤ) h + off1 := by
      intro h hh
      unfold V7.n at hh
      have e : ev7 (bB : ℤ) h + (off1 : ℤ) = (h.a + hH) + bB * ((h.b + hH) + bB * ((h.c + hH) +
          bB * ((h.d + hH) + bB * ((h.e + hH) + bB * ((h.f + hH) + bB * (h.g + hH)))))) := by
        unfold ev7 off1
        push_cast
        ring
      rw [e]
      have b0 : (0 : ℤ) ≤ (bB : ℤ) := Nat.cast_nonneg _
      have := (by omega : 0 ≤ h.a + hH)
      have := (by omega : 0 ≤ h.b + hH)
      have := (by omega : 0 ≤ h.c + hH)
      have := (by omega : 0 ≤ h.d + hH)
      have := (by omega : 0 ≤ h.e + hH)
      have := (by omega : 0 ≤ h.f + hH)
      have := (by omega : 0 ≤ h.g + hH)
      positivity
    have b7 : (0 : ℤ) ≤ (bB7 : ℤ) := Nat.cast_nonneg _
    cases l with
    | nil =>
      simp only [eL7, zero_add]
      exact Nat.cast_nonneg _
    | cons h l =>
      have hn' : h.n + nL7 l < hH := by simpa [nL7] using hn
      have a := key h (by omega)
      have b := mul_nonneg b7 (ih l (by simpa using hl) (by omega))
      simp only [eL7, off]
      push_cast at *
      linarith

/-- **`mkS` is correct**: N is the packed form of an exact row l; p is close to its value. -/
theorem mkS_ok {M : ℕ} {P : ℤ} {e : ℕ} (l : List V7) (hl : l.length ≤ M) (hn : nL7 l < hH)
    (hP : P = eL7 (bB7 : ℤ) (bB : ℤ) l) :
    (mkS M P e).Ok M ∧ ∀ {A : Type*} [CommRing A] {x v : A} {N : A → ℝ}, Size x v N → ∀ p : A,
      N ((dD : A) * p - eL7 x v l) ≤ e →
      N (p - eL x v (mkS M P e).F) ≤ (mkS M P e).e := by
  have N0 : (((P + (off M : ℕ)).toNat : ℕ) : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ) := by
    rw [hP, Int.toNat_of_nonneg (off_nn M l hl hn)]
  obtain ⟨d1, d2, d3⟩ := dec_ok M l _ hl hn N0
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · show nL (dec M _).1 ≤ (dec M _).2.1
    rw [d1, d2]
  · show (dec M _).1.length ≤ M
    rw [d1, len_cut]
  · intro A _ x v N s p hp
    have d0 : (0 : ℝ) < (dD : ℝ) := by unfold dD; norm_num
    show N (p - eL x v (dec M _).1) ≤ (((dec M _).2.2 + 4 * M * dD + e) / dD + 1 : ℕ)
    refine le_of_mul_le_mul_left ((s.sc _).trans ?_) d0
    rw [d1, d3]
    have c := s.cut M l hl
    have a := s.add ((dD : A) * p - eL7 x v l) (eL7 x v l - (dD : A) * eL x v (cut M l))
    have e1 : (dD : A) * p - eL7 x v l + (eL7 x v l - (dD : A) * eL x v (cut M l)) =
        (dD : A) * (p - eL x v (cut M l)) := by ring
    rw [e1] at a
    have q : lost l + 4 * M * dD + e ≤ dD * ((lost l + 4 * M * dD + e) / dD + 1) := by
      have := Nat.lt_mul_div_succ (lost l + 4 * M * dD + e) (by unfold dD; norm_num : 0 < dD)
      exact this.le
    have q' : (lost l : ℝ) + 4 * M * dD + e ≤ dD * (((lost l + 4 * M * dD + e) / dD + 1 : ℕ) : ℝ) := by
      exact_mod_cast q
    linarith

end FHTZeros.TM
