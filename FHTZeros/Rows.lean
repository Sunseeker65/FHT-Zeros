import FHTZeros.Pack

/-!
# Sums and products of rows, and scalars
-/

namespace FHTZeros
set_option linter.unusedVariables false

/-! ### The computation -/

def V4.z : V4 := ⟨0, 0, 0, 0⟩
def V4.add (p q : V4) : V4 := ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩
def V4.sm (k : ℤ) (p : V4) : V4 := ⟨k * p.a, k * p.b, k * p.c, k * p.d⟩

def ad4 : List V4 → List V4 → List V4
  | [], l => l
  | p :: k, [] => p :: k
  | p :: k, q :: l => p.add q :: ad4 k l

def Row.zero : Row := ⟨0, [], 0, 0⟩
def Row.add (r s : Row) : Row := ⟨r.P + s.P, ad4 r.F s.F, r.n + s.n, r.e + s.e⟩
def Row.sm (k : ℤ) (r : Row) : Row :=
  ⟨k * r.P, r.F.map (V4.sm k), k.natAbs * r.n, k.natAbs * r.e⟩

/-- The error of a product, in units of 1/`dD`². -/
def erm (r s : Row) : ℕ := r.n * s.e + r.e * (s.n + s.e)

def rget : List Row → ℕ → Row
  | [], _ => Row.zero
  | a :: _, 0 => a
  | _ :: l, k + 1 => rget l k

/-- Σ_{i ≤ k} f_i g_{r−i}: packed product, error, bound for the coefficients. -/
def cvP (f g : List Row) (r : ℕ) : ℕ → ℤ × ℕ × ℕ
  | 0 => ((rget f 0).P * (rget g r).P, erm (rget f 0) (rget g r), (rget f 0).n * (rget g r).n)
  | k + 1 =>
    let a := rget f (k + 1)
    let b := rget g (r - (k + 1))
    let s := cvP f g r k
    (a.P * b.P + s.1, erm a b + s.2.1, a.n * b.n + s.2.2)

/-! ### Exact rows behind packed integers -/

section
variable {A : Type*} [CommRing A] {x v : A} {N : A → ℝ}

/-- P is the packed form of an exact row of at most M words with coefficient sum ≤ b and value p. -/
def Rep (x v : A) (M b : ℕ) (P : ℤ) (p : A) : Prop :=
  ∃ l : List V7, l.length ≤ M ∧ nL7 l ≤ b ∧ P = eL7 (bB7 : ℤ) (bB : ℤ) l ∧ eL7 x v l = p

theorem Rep.add {M b b' : ℕ} {P P' : ℤ} {p p' : A} (h : Rep x v M b P p) (h' : Rep x v M b' P' p') :
    Rep x v M (b + b') (P + P') (p + p') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨ad7 l l', ?_, (nL7_ad l l').trans (add_le_add h2 h2'), ?_, ?_⟩
  · rw [len_ad]
    exact max_le h1 h1'
  · rw [eL7_ad, h3, h3']
  · rw [eL7_ad, h4, h4']

theorem Rep.mono {M M' b b' : ℕ} {P : ℤ} {p : A} (h : Rep x v M b P p) (hM : M ≤ M') (hb : b ≤ b') :
    Rep x v M' b' P p := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hM, h2.trans hb, h3⟩

theorem Rep.mul {M M' : ℕ} {r s : Row} (h : r.Ok (M + 1)) (h' : s.Ok (M' + 1)) :
    Rep x v (M + M' + 1) (r.n * s.n) (r.P * s.P) (eL x v r.F * eL x v s.F) :=
  ⟨cvL r.F s.F, len_cv' _ _ _ _ h.l h'.l, (nL7_cv _ _).trans (Nat.mul_le_mul h.n h'.n), by
    rw [h.P, h'.P, pkL_ev, pkL_ev, eL7_cv], eL7_cv x v _ _⟩

theorem Rep.zero (M b : ℕ) : Rep x v M b 0 0 := ⟨[], by simp, by simp [nL7], rfl, rfl⟩

/-- **Rounding**: the row `mkR` stands for p if D p is close to the exact row. -/
theorem Rep.mk (s : Size x v N) {M b e : ℕ} {P : ℤ} {q p : A} (h : Rep x v M b P q) (hb : b < hH)
    (hp : N ((dD : A) * p - q) ≤ e) : (mkR M P e).Has x v N M p := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨o, k⟩ := mkR_ok (e := e) l h1 (h2.trans_lt hb) h3
  exact ⟨o, k s p (by rwa [h4])⟩

/-! ### Rows -/

theorem ev4_add (p q : V4) : ev4 v (p.add q) = ev4 v p + ev4 v q := by
  unfold ev4 V4.add
  push_cast
  ring

theorem ev4_sm (k : ℤ) (p : V4) : ev4 v (p.sm k) = (k : A) * ev4 v p := by
  unfold ev4 V4.sm
  push_cast
  ring

theorem V4.n_add (p q : V4) : (p.add q).n ≤ p.n + q.n := by
  unfold V4.n V4.add
  dsimp only
  have h1 := Int.natAbs_add_le p.a q.a
  have h2 := Int.natAbs_add_le p.b q.b
  have h3 := Int.natAbs_add_le p.c q.c
  have h4 := Int.natAbs_add_le p.d q.d
  linarith

theorem V4.n_sm (k : ℤ) (p : V4) : (p.sm k).n = k.natAbs * p.n := by
  unfold V4.n V4.sm
  simp only [Int.natAbs_mul]
  ring

theorem eL_ad (x v : A) : ∀ k l : List V4, eL x v (ad4 k l) = eL x v k + eL x v l
  | [], l => by simp [ad4, eL]
  | p :: k, [] => by simp [ad4, eL]
  | p :: k, q :: l => by
      simp only [ad4, eL, ev4_add, eL_ad x v k l]
      ring

theorem nL_ad : ∀ k l : List V4, nL (ad4 k l) ≤ nL k + nL l
  | [], l => by simp [ad4, nL]
  | p :: k, [] => by simp [ad4, nL]
  | p :: k, q :: l => by
      have h := nL_ad k l
      have i := V4.n_add p q
      simp only [ad4, nL, List.map_cons, List.sum_cons] at *
      omega

theorem len_ad4 : ∀ k l : List V4, (ad4 k l).length = max k.length l.length
  | [], l => by simp [ad4]
  | p :: k, [] => by simp [ad4]
  | p :: k, q :: l => by
      simp only [ad4, List.length_cons, len_ad4 k l]
      omega

theorem eL_sm (x v : A) (k : ℤ) : ∀ l : List V4, eL x v (l.map (V4.sm k)) = (k : A) * eL x v l
  | [] => by simp [eL]
  | p :: l => by
      simp only [List.map_cons, eL, ev4_sm, eL_sm x v k l]
      ring

theorem nL_sm (k : ℤ) : ∀ l : List V4, nL (l.map (V4.sm k)) = k.natAbs * nL l
  | [] => by simp [nL]
  | p :: l => by
      have h := nL_sm k l
      simp only [nL, List.map_cons, List.sum_cons, V4.n_sm] at *
      rw [h]
      ring

theorem Row.Ok.zero (M : ℕ) : Row.zero.Ok M := ⟨rfl, le_rfl, Nat.zero_le _⟩

theorem Row.Ok.mono {r : Row} {M M' : ℕ} (h : r.Ok M) (l : M ≤ M') : r.Ok M' :=
  ⟨h.P, h.n, h.l.trans l⟩

theorem Row.Ok.add {r s : Row} {M : ℕ} (h : r.Ok M) (h' : s.Ok M) : (r.add s).Ok M := by
  refine ⟨?_, (nL_ad _ _).trans (add_le_add h.n h'.n), ?_⟩
  · show r.P + s.P = pkL (ad4 r.F s.F)
    rw [pkL_ev, eL_ad, ← pkL_ev, ← pkL_ev, h.P, h'.P]
  · show (ad4 r.F s.F).length ≤ M
    rw [len_ad4]
    exact max_le h.l h'.l

theorem Row.Ok.sm {r : Row} {M : ℕ} (k : ℤ) (h : r.Ok M) : (r.sm k).Ok M := by
  refine ⟨?_, ?_, ?_⟩
  · show k * r.P = pkL (r.F.map (V4.sm k))
    rw [pkL_ev, eL_sm, ← pkL_ev, h.P]
    simp
  · show nL (r.F.map (V4.sm k)) ≤ k.natAbs * r.n
    rw [nL_sm]
    exact Nat.mul_le_mul_left _ h.n
  · show (r.F.map (V4.sm k)).length ≤ M
    rw [List.length_map]
    exact h.l

theorem Row.Has.mono {r : Row} {M M' : ℕ} {p : A} (h : r.Has x v N M p) (l : M ≤ M') :
    r.Has x v N M' p := ⟨h.ok.mono l, h.h⟩

theorem Row.Has.zero (s : Size x v N) (M : ℕ) : Row.zero.Has x v N M 0 :=
  ⟨Row.Ok.zero M, by simp [Row.zero, eL, s.zero]⟩

theorem Row.Has.add (s : Size x v N) {r t : Row} {M : ℕ} {p q : A} (h : r.Has x v N M p)
    (h' : t.Has x v N M q) : (r.add t).Has x v N M (p + q) := by
  refine ⟨h.ok.add h'.ok, ?_⟩
  show N (p + q - eL x v (ad4 r.F t.F)) ≤ ((r.e + t.e : ℕ) : ℝ)
  rw [eL_ad, show p + q - (eL x v r.F + eL x v t.F) = p - eL x v r.F + (q - eL x v t.F) by ring,
    Nat.cast_add]
  exact (s.add _ _).trans (add_le_add h.h h'.h)

theorem Row.Has.sm (s : Size x v N) {r : Row} {M : ℕ} {p : A} (k : ℤ) (h : r.Has x v N M p) :
    (r.sm k).Has x v N M ((k : A) * p) := by
  refine ⟨h.ok.sm k, ?_⟩
  show N ((k : A) * p - eL x v (r.F.map (V4.sm k))) ≤ ((k.natAbs * r.e : ℕ) : ℝ)
  rw [eL_sm, ← mul_sub, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  exact (s.mul _ _).trans (mul_le_mul (s.int k) h.h (s.nn _) (abs_nonneg _))

theorem Row.Has.size (s : Size x v N) {r : Row} {M : ℕ} {p : A} (h : r.Has x v N M p) :
    N p ≤ (r.n : ℝ) + r.e := by
  have a := s.add (eL x v r.F) (p - eL x v r.F)
  rw [add_sub_cancel] at a
  have b := s.eL r.F
  have c : (nL r.F : ℝ) ≤ r.n := by exact_mod_cast h.ok.n
  linarith [h.h]

/-- The error of a product. -/
theorem Row.Has.erm (s : Size x v N) {r t : Row} {M M' : ℕ} {p q : A} (h : r.Has x v N M p)
    (h' : t.Has x v N M' q) : N (p * q - eL x v r.F * eL x v t.F) ≤ (FHTZeros.erm r t : ℝ) := by
  have e : p * q - eL x v r.F * eL x v t.F =
      eL x v r.F * (q - eL x v t.F) + (p - eL x v r.F) * q := by ring
  have a := s.mul (eL x v r.F) (q - eL x v t.F)
  have b := s.mul (p - eL x v r.F) q
  have c : N (eL x v r.F) ≤ r.n := (s.eL r.F).trans (by exact_mod_cast h.ok.n)
  have d := mul_le_mul c h'.h (s.nn _) (Nat.cast_nonneg _)
  have f := mul_le_mul h.h (h'.size s) (s.nn _) (Nat.cast_nonneg _)
  rw [e]
  unfold FHTZeros.erm
  push_cast
  linarith [s.add (eL x v r.F * (q - eL x v t.F)) ((p - eL x v r.F) * q)]

theorem rget_ge : ∀ (l : List Row) (j : ℕ), l.length ≤ j → rget l j = Row.zero
  | [], _, _ => rfl
  | a :: l, 0, h => absurd h (by simp)
  | a :: l, j + 1, h => rget_ge l j (by simpa using h)

/-- The row r of a product of two sums of rows. -/
theorem cvP_ok (s : Size x v N) (f g : List Row) (p q : ℕ → A) (r : ℕ)
    (hf : ∀ i ≤ r, (rget f i).Has x v N (i + 1) (p i))
    (hg : ∀ i ≤ r, (rget g i).Has x v N (i + 1) (q i)) : ∀ k : ℕ, k ≤ r →
    ∃ y : A, Rep x v (r + 1) (cvP f g r k).2.2 (cvP f g r k).1 y ∧
      N (∑ i ∈ Finset.range (k + 1), p i * q (r - i) - y) ≤ ((cvP f g r k).2.1 : ℝ)
  | 0, _ => by
      have a := hf 0 (Nat.zero_le _)
      have b := hg r le_rfl
      refine ⟨_, (Rep.mul a.ok b.ok).mono (by omega) le_rfl, ?_⟩
      simp only [zero_add, Finset.sum_range_one, Nat.sub_zero]
      exact a.erm s b
  | k + 1, h => by
      obtain ⟨y, h1, h2⟩ := cvP_ok s f g p q r hf hg k (by omega)
      have a := hf (k + 1) h
      have b := hg (r - (k + 1)) (Nat.sub_le _ _)
      refine ⟨_, ((Rep.mul a.ok b.ok).mono (by omega) le_rfl).add h1, ?_⟩
      rw [Finset.sum_range_succ]
      have c := a.erm s b
      have d := s.add (p (k + 1) * q (r - (k + 1)) -
        eL x v (rget f (k + 1)).F * eL x v (rget g (r - (k + 1))).F)
        (∑ i ∈ Finset.range (k + 1), p i * q (r - i) - y)
      have e : ∑ i ∈ Finset.range (k + 1), p i * q (r - i) + p (k + 1) * q (r - (k + 1)) -
          (eL x v (rget f (k + 1)).F * eL x v (rget g (r - (k + 1))).F + y) =
          p (k + 1) * q (r - (k + 1)) - eL x v (rget f (k + 1)).F * eL x v (rget g (r - (k + 1))).F +
          (∑ i ∈ Finset.range (k + 1), p i * q (r - i) - y) := by ring
      rw [e]
      refine d.trans ?_
      show _ ≤ ((FHTZeros.erm (rget f (k + 1)) (rget g (r - (k + 1))) + (cvP f g r k).2.1 : ℕ) : ℝ)
      push_cast
      linarith
end

/-! ### The real numbers as a ring with a size -/

theorem size_real {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) : Size x v (fun a => |a|) :=
  ⟨abs_add_le, fun a b => (abs_mul a b).le, abs_nonneg, fun _ => le_rfl, hx, hv, fun a => by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (dD : ℝ))]⟩

/-! ### Scalars -/

/-- A number that depends on n: one word, in units of 1/`dD`, valid if g = true. -/
structure Sc where
  r : Row
  g : Bool

/-- s stands for the number a, at the place v in the interval. -/
def Sc.Is (v : ℝ) (s : Sc) (a : ℝ) : Prop :=
  s.g = true → s.r.Has 0 v (fun a => |a|) 1 ((dD : ℝ) * a)

def Sc.add (s t : Sc) : Sc := ⟨s.r.add t.r, s.g && t.g⟩
def Sc.sm (k : ℤ) (s : Sc) : Sc := ⟨s.r.sm k, s.g⟩
def Sc.mul (s t : Sc) : Sc :=
  ⟨mkR 1 (s.r.P * t.r.P) (erm s.r t.r), s.g && t.g && Nat.blt (s.r.n * t.r.n) hH⟩

def row1 (w : V4) (e : ℕ) : Row := ⟨pk4 w, [w], w.n, e⟩

variable {v : ℝ}

theorem Sc.Is.add (hv : |v| ≤ 1) {s t : Sc} {a b : ℝ} (hs : s.Is v a) (ht : t.Is v b) :
    (s.add t).Is v (a + b) := fun h => by
  have h' : s.g = true ∧ t.g = true := by simpa [Sc.add] using h
  have k := (hs h'.1).add (size_real (by simp) hv) (ht h'.2)
  rw [mul_add]
  exact k

theorem Sc.Is.sm (hv : |v| ≤ 1) {s : Sc} {a : ℝ} (k : ℤ) (hs : s.Is v a) :
    (s.sm k).Is v (k * a) := fun h => by
  have q := (hs h).sm (size_real (by simp) hv) k
  rw [show (dD : ℝ) * (k * a) = (k : ℝ) * (dD * a) by ring]
  exact q

theorem Sc.Is.mul (hv : |v| ≤ 1) {s t : Sc} {a b : ℝ} (hs : s.Is v a) (ht : t.Is v b) :
    (s.mul t).Is v (a * b) := fun h => by
  have h' : (s.g = true ∧ t.g = true) ∧ s.r.n * t.r.n < hH := by
    simpa [Sc.mul, Nat.blt_eq] using h
  have z := size_real (x := 0) (by simp) hv
  have p := hs h'.1.1
  have q := ht h'.1.2
  refine Rep.mk z ((Rep.mul (M := 0) (M' := 0) p.ok q.ok).mono le_rfl le_rfl) h'.2 ?_
  have e := p.erm z q
  rw [show (dD : ℝ) * (dD * (a * b)) = dD * a * (dD * b) by ring]
  exact e

theorem Row.Ok.one (w : V4) (e : ℕ) : (row1 w e).Ok 1 :=
  ⟨by simp [row1, pkL], by simp [row1, nL], by simp [row1]⟩

theorem has_one {w : V4} {e : ℕ} {a : ℝ} (h : |a - ev4 v w| ≤ e) :
    (row1 w e).Has 0 v (fun a => |a|) 1 a :=
  ⟨Row.Ok.one w e, by simpa [row1, eL] using h⟩

end FHTZeros
