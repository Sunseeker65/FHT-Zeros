import FHTZeros.Pack

/-!
# Many digits at once

`mkS` reads the digits of a packed product one after the other. Here the same row is found with a few
operations on the whole number: `Nat.land` with a mask rounds all digits together, and the remainder
modulo `bB` − 1 is the sum of the digits. `mkR_ok` is the same statement as `mkS_ok`.
The operations are written as `Nat.add`, `Nat.mul`, …, because the kernel then has nothing to unfold.
-/

namespace FHTZeros.TM
open Finset
set_option linter.unusedVariables false

/-! ### The computation -/

/-- `bB` = 2^`lB`, `dD` = 2^`lD`, `hD` = 2^`lHD`, `hH` = 2^`lHH` -/
def lB : ℕ := 192
def lD : ℕ := 64
def lHD : ℕ := 127
def lHH : ℕ := 191

/-- `bB7`^M = 2^(`sM` M) -/
def sM (M : ℕ) : ℕ := Nat.mul 1344 M
def lo (k x : ℕ) : ℕ := Nat.land x (Nat.sub (Nat.pow 2 k) 1)
/-- 1 + `bB7` + `bB7`² + …, M terms -/
def onM (M : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow bB7 M) 1) (Nat.sub bB7 1)
def ofM (M : ℕ) : ℕ := Nat.mul off1 (onM M)
/-- the digits 1111000 and 0000111 -/
def m4 : ℕ := 1 + bB * (1 + bB * (1 + bB))
def m3 : ℕ := bB ^ 4 * (1 + bB * (1 + bB))

/-- Σ |u_i − h| for the digits u_i < 2h of X; I has the digit 1 at the places i. -/
def absS (h lh X I : ℕ) : ℕ :=
  let s := Nat.shiftRight (Nat.land X (Nat.mul h I)) lh
  let p := Nat.land X (Nat.mul s (Nat.sub (Nat.mul 2 h) 1))
  Nat.mod (Nat.sub (Nat.add p (Nat.mul h (Nat.sub I s))) (Nat.add (Nat.mul h s) (Nat.sub X p))) (Nat.sub bB 1)

/-- All digits with place < 4 in their word, divided by `dD`. -/
def rnd (M T : ℕ) : ℕ := Nat.shiftRight (Nat.land T (Nat.mul (Nat.sub bB dD) (Nat.mul m4 (onM M)))) lD
/-- The sum of the digits with place ≥ 4. -/
def hiS (M T : ℕ) : ℕ :=
  let J := Nat.mul m3 (onM M)
  absS hH lHH (Nat.land T (Nat.mul (Nat.sub bB 1) J)) J

def mkN (M T e : ℕ) : Row :=
  let U := rnd M T
  let I := Nat.mul m4 (onM M)
  ⟨Int.subNatNat U (Nat.mul hD I), (dec M T).1, absS hD lHD U I,
    Nat.add (Nat.div (Nat.add (hiS M T) (Nat.add (Nat.mul (Nat.mul 4 M) dD) e)) dD) 1⟩

/-- A row from a packed product with error e in units of 1/`dD`². -/
def mkR (M : ℕ) (N : ℤ) (e : ℕ) : Row := mkN M (lo (sM M) (Int.toNat (Int.add N (Int.ofNat (ofM M))))) e

/-! ### Powers of two -/

theorem bB_two : bB = 2 ^ lB := by unfold bB lB; norm_num
theorem dD_two : dD = 2 ^ lD := by unfold dD lD; norm_num
theorem hD_two : hD = 2 ^ lHD := by unfold hD lHD; norm_num
theorem hH_two : hH = 2 ^ lHH := by unfold hH lHH; norm_num
theorem bB_pos : 0 < bB := by unfold bB; norm_num
theorem bB7_two (M : ℕ) : bB7 ^ M = 2 ^ sM M := by
  rw [bB7_eq, bB_two, ← pow_mul, ← pow_mul]
  congr 1
  show 192 * (7 * M) = 1344 * M
  ring

theorem lo_eq (k x : ℕ) : lo k x = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

theorem shr_eq (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

theorem land_split {k x y a c : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    Nat.land (x + a * 2 ^ k) (y + c * 2 ^ k) = Nat.land x y + Nat.land a c * 2 ^ k := by
  have h : (x + a * 2 ^ k) &&& (y + c * 2 ^ k) = (x &&& y) + (a &&& c) * 2 ^ k := by
    have p : (0 : ℕ) < 2 ^ k := by positivity
    have e1 : ((x + a * 2 ^ k) &&& (y + c * 2 ^ k)) % 2 ^ k = x &&& y := by
      rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy]
    have e2 : ((x + a * 2 ^ k) &&& (y + c * 2 ^ k)) / 2 ^ k = a &&& c := by
      rw [Nat.and_div_two_pow, Nat.add_mul_div_right _ _ p, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt hx,
        Nat.div_eq_of_lt hy, zero_add, zero_add]
    have := Nat.mod_add_div ((x + a * 2 ^ k) &&& (y + c * 2 ^ k)) (2 ^ k)
    rw [e1, e2] at this
    linarith
  exact h

/-- Only the bits from k on. -/
theorem land_high {k l x : ℕ} (hx : x < 2 ^ (k + l)) : Nat.land x (2 ^ (k + l) - 2 ^ k) = x / 2 ^ k * 2 ^ k := by
  have p : (0 : ℕ) < 2 ^ k := by positivity
  have e : 2 ^ (k + l) - 2 ^ k = 0 + (2 ^ l - 1) * 2 ^ k := by
    rw [pow_add, Nat.sub_mul, one_mul, mul_comm (2 ^ k), zero_add]
  have q : x / 2 ^ k < 2 ^ l := by
    rw [Nat.div_lt_iff_lt_mul p, ← pow_add, add_comm]
    exact hx
  have z : Nat.land (x % 2 ^ k) 0 = 0 := Nat.and_zero _
  have w : Nat.land (x / 2 ^ k) (2 ^ l - 1) = x / 2 ^ k := by
    show x / 2 ^ k &&& (2 ^ l - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt q]
  have s := land_split (k := k) (x := x % 2 ^ k) (y := 0) (a := x / 2 ^ k) (c := 2 ^ l - 1)
    (Nat.mod_lt _ p) p
  rw [show x % 2 ^ k + x / 2 ^ k * 2 ^ k = x by
    have := Nat.mod_add_div x (2 ^ k)
    linarith, z, w] at s
  rw [e, s, zero_add]

/-! ### Numbers with given digits -/

/-- The number with the digits d_0, …, d_(L−1). -/
def vc (L : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ range L, d i * bB ^ i

theorem vc_congr {L : ℕ} {d e : ℕ → ℕ} (h : ∀ i < L, d i = e i) : vc L d = vc L e :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem vc_mul (L k : ℕ) (d : ℕ → ℕ) : Nat.mul k (vc L d) = vc L fun i => k * d i := by
  show k * vc L d = _
  unfold vc
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem vc_add (L : ℕ) (d e : ℕ → ℕ) : Nat.add (vc L d) (vc L e) = vc L fun i => d i + e i := by
  show vc L d + vc L e = _
  unfold vc
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem vc_sub (L : ℕ) (d e : ℕ → ℕ) (h : ∀ i < L, e i ≤ d i) :
    Nat.sub (vc L d) (vc L e) = vc L fun i => d i - e i := by
  have k : vc L (fun i => d i - e i) + vc L e = vc L d := by
    rw [show vc L (fun i => d i - e i) + vc L e = Nat.add (vc L fun i => d i - e i) (vc L e) from rfl, vc_add]
    exact vc_congr fun i hi => Nat.sub_add_cancel (h i hi)
  show vc L d - vc L e = _
  omega

theorem vc_lt {L : ℕ} {d : ℕ → ℕ} (h : ∀ i < L, d i < bB) : vc L d < bB ^ L := by
  induction L with
  | zero => simp [vc]
  | succ L ih =>
    have a := ih fun i hi => h i (by omega)
    have b := Nat.mul_le_mul_right (bB ^ L) (h L (by omega) : d L + 1 ≤ bB)
    unfold vc at *
    rw [sum_range_succ, pow_succ]
    linarith

theorem vc_land {L : ℕ} {d e : ℕ → ℕ} (h : ∀ i < L, d i < bB) (h' : ∀ i < L, e i < bB) :
    Nat.land (vc L d) (vc L e) = vc L fun i => Nat.land (d i) (e i) := by
  induction L with
  | zero =>
    unfold vc
    simp only [range_zero, sum_empty]
    rfl
  | succ L ih =>
    have a := vc_lt (L := L) fun i hi => h i (by omega)
    have b := vc_lt (L := L) fun i hi => h' i (by omega)
    have c := ih (fun i hi => h i (by omega)) fun i hi => h' i (by omega)
    unfold vc at *
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ← c]
    rw [show bB ^ L = 2 ^ (lB * L) by rw [bB_two, pow_mul]] at *
    exact land_split a b

theorem vc_div {L k : ℕ} (hk : 0 < k) (d : ℕ → ℕ) : vc L (fun i => k * d i) / k = vc L d := by
  rw [← vc_mul]
  exact Nat.mul_div_cancel_left _ hk

/-- The digit sum is the remainder modulo `bB` − 1. -/
theorem vc_mod {L : ℕ} {d : ℕ → ℕ} (h : ∑ i ∈ range L, d i < bB - 1) :
    Nat.mod (vc L d) (Nat.sub bB 1) = ∑ i ∈ range L, d i := by
  show vc L d % (bB - 1) = _
  have b1 : bB ≡ 1 [MOD (bB - 1)] :=
    ((Nat.modEq_iff_dvd' bB_pos).2 (dvd_refl _)).symm
  have : vc L d ≡ ∑ i ∈ range L, d i [MOD (bB - 1)] := by
    unfold vc
    clear h
    induction L with
    | zero => rfl
    | succ L ih =>
      rw [sum_range_succ, sum_range_succ]
      refine ih.add ?_
      simpa using (Nat.ModEq.refl (d L)).mul (b1.pow L)
  rw [this, Nat.mod_eq_of_lt h]

/-! ### Sums of distances -/

theorem absS_eq {L h lh : ℕ} {u δ : ℕ → ℕ} (hh : h = 2 ^ lh) (hb : 2 * h ≤ bB)
    (h1 : ∀ i < L, δ i = 0 ∨ δ i = 1) (h2 : ∀ i < L, u i ≤ (2 * h - 1) * δ i)
    (h3 : ∑ i ∈ range L, ((u i : ℤ) - h * δ i).natAbs < bB - 1) :
    absS h lh (vc L u) (vc L δ) = ∑ i ∈ range L, ((u i : ℤ) - h * δ i).natAbs := by
  have hp : 0 < h := by rw [hh]; positivity
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, s = fun i => u i / h := ⟨_, rfl⟩
  have ub : ∀ i < L, u i < 2 * h := fun i hi => by
    rcases h1 i hi with d | d <;> have := h2 i hi <;> rw [d] at this <;> omega
  have sv : ∀ i < L, s i = 0 ∧ u i < h ∨ s i = 1 ∧ h ≤ u i ∧ δ i = 1 := fun i hi => by
    rw [hs]
    have a := ub i hi
    by_cases c : u i < h
    · exact Or.inl ⟨Nat.div_eq_of_lt c, c⟩
    · refine Or.inr ⟨?_, by omega, ?_⟩
      · show u i / h = 1
        rw [Nat.div_eq_iff hp]
        omega
      · rcases h1 i hi with d | d
        · have := h2 i hi
          rw [d] at this
          omega
        · exact d
  have e1 : Nat.shiftRight (Nat.land (vc L u) (Nat.mul h (vc L δ))) lh = vc L s := by
    rw [vc_mul, vc_land (fun i hi => (ub i hi).trans_le hb) (fun i hi => by
      rcases h1 i hi with d | d <;> rw [d] <;> omega), shr_eq, ← hh, ← vc_div hp s]
    congr 1
    refine vc_congr fun i hi => ?_
    have a := ub i hi
    have key : ∀ x < 2 * h, Nat.land x h = h * (x / h) := by
      intro x hx
      have q := land_high (k := lh) (l := 1) (x := x) (by rw [pow_succ, ← hh]; omega)
      rw [pow_succ, ← hh, show h * 2 - h = h by omega] at q
      rw [q, mul_comm]
    rw [hs]
    rcases h1 i hi with d | d
    · have := h2 i hi
      rw [d] at this
      have u0 : u i = 0 := by omega
      rw [d, u0]
      simp
      exact Or.inr (by omega)
    · rw [d, mul_one]
      exact key _ a
  have e2 : Nat.land (vc L u) (Nat.mul (vc L s) (Nat.sub (Nat.mul 2 h) 1)) = vc L fun i => s i * u i := by
    rw [show Nat.mul (vc L s) (Nat.sub (Nat.mul 2 h) 1) = Nat.mul (2 * h - 1) (vc L s) from mul_comm _ _, vc_mul,
      vc_land (fun i hi => (ub i hi).trans_le hb) (fun i hi => by
        rcases sv i hi with d | d <;> rw [d.1] <;> omega)]
    refine vc_congr fun i hi => ?_
    rcases sv i hi with d | d
    · rw [d.1]
      simp
    · rw [d.1, mul_one, one_mul]
      have a := ub i hi
      show u i &&& (2 * h - 1) = u i
      rw [hh, ← pow_succ', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by rw [pow_succ', ← hh]; exact a)]
  unfold absS
  simp only []
  rw [e1, e2, vc_sub _ _ _ (fun i hi => by
    rcases sv i hi with d | d
    · omega
    · omega), vc_sub _ _ _ (fun i hi => by
    rcases sv i hi with d | d
    · rw [d.1]; omega
    · rw [d.1]; omega), vc_mul, vc_mul, vc_add, vc_add, vc_sub]
  · have : vc L (fun i => s i * u i + h * (δ i - s i) - (h * s i + (u i - s i * u i))) =
        vc L fun i => ((u i : ℤ) - h * δ i).natAbs := by
      refine vc_congr fun i hi => ?_
      rcases sv i hi with d | d
      · rw [d.1]
        rcases h1 i hi with z | z
        · have := h2 i hi
          rw [z] at this ⊢
          have u0 : u i = 0 := by omega
          simp [u0]
        · rw [z]
          have := d.2
          simp only [zero_mul, mul_zero, zero_add, Nat.sub_zero, mul_one, Nat.cast_one]
          omega
      · rw [d.1, d.2.2]
        have := d.2.1
        simp only [one_mul, Nat.sub_self, mul_zero, add_zero, mul_one, Nat.cast_one]
        omega
    rw [this]
    exact vc_mod h3
  · intro i hi
    rcases sv i hi with d | d
    · rw [d.1]
      rcases h1 i hi with z | z
      · have := h2 i hi
        rw [z] at this ⊢
        omega
      · rw [z]
        have := d.2
        omega
    · rw [d.1, d.2.2]
      have := d.2.1
      omega

/-! ### The digits of a row -/

def cf (h : V7) : ℕ → ℤ
  | 0 => h.a
  | 1 => h.b
  | 2 => h.c
  | 3 => h.d
  | 4 => h.e
  | 5 => h.f
  | 6 => h.g
  | _ => 0

def dig : List V7 → ℕ → ℤ
  | [], _ => 0
  | h :: l, i => if i < 7 then cf h i else dig l (i - 7)

/-- place < 4 in the word, place ≥ 4 in the word -/
def lw (i : ℕ) : ℕ := if i % 7 < 4 then 1 else 0
def hw (i : ℕ) : ℕ := if i % 7 < 4 then 0 else 1

theorem dig_nil (i : ℕ) : dig [] i = 0 := rfl
theorem dig_cons (h : V7) (l : List V7) (i : ℕ) : dig (h :: l) (7 + i) = dig l i := by
  unfold dig
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  cases l <;> rfl

theorem blk {β : Type*} [AddCommMonoid β] (M : ℕ) (f : ℕ → β) : ∑ i ∈ range (7 * (M + 1)), f i =
    (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6) + ∑ i ∈ range (7 * M), f (7 + i) := by
  rw [show 7 * (M + 1) = 7 + 7 * M by ring, sum_range_add]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]

theorem lw_7 (i : ℕ) : lw (7 + i) = lw i := by unfold lw; rw [Nat.add_mod_left]
theorem hw_7 (i : ℕ) : hw (7 + i) = hw i := by unfold hw; rw [Nat.add_mod_left]
theorem lw_01 (i : ℕ) : lw i = 0 ∨ lw i = 1 := by unfold lw; split <;> simp
theorem hw_01 (i : ℕ) : hw i = 0 ∨ hw i = 1 := by unfold hw; split <;> simp

theorem p7 (i : ℕ) : (bB : ℤ) ^ (7 + i) = (bB7 : ℤ) * (bB : ℤ) ^ i := by
  rw [bB7_eq, pow_add]
  push_cast
  ring

theorem dig_ev : ∀ (M : ℕ) (l : List V7), l.length ≤ M →
    ∑ i ∈ range (7 * M), dig l i * (bB : ℤ) ^ i = eL7 (bB7 : ℤ) (bB : ℤ) l
  | _, [], _ => by simp [dig_nil, eL7]
  | 0, h :: l, hl => absurd hl (by simp)
  | M + 1, h :: l, hl => by
      have i := dig_ev M l (by simpa using hl)
      rw [blk]
      simp only [dig_cons, p7]
      rw [show ∑ i ∈ range (7 * M), dig l i * ((bB7 : ℤ) * (bB : ℤ) ^ i) = (bB7 : ℤ) * eL7 (bB7 : ℤ) (bB : ℤ) l by
        rw [← i, mul_sum]
        exact sum_congr rfl fun _ _ => by ring]
      simp only [dig, cf, eL7, ev7]
      norm_num
      ring

theorem dig_cut : ∀ (M : ℕ) (l : List V7),
    ∑ i ∈ range (7 * M), (lw i : ℤ) * (dig l i / (dD : ℤ)) * (bB : ℤ) ^ i = pkL (cut M l)
  | 0, _ => by simp [cut, pkL]
  | M + 1, [] => by
      have i := dig_cut M []
      rw [blk]
      simp only [dig_nil, p7, Int.zero_ediv, mul_zero, zero_mul, sum_const_zero, cut, pkL, pk4, V7.dv, V7.z] at *
      rw [← i]
      simp
  | M + 1, h :: l => by
      have i := dig_cut M l
      rw [blk]
      simp only [dig_cons, p7, lw_7]
      rw [show ∑ i ∈ range (7 * M), (lw i : ℤ) * (dig l i / (dD : ℤ)) * ((bB7 : ℤ) * (bB : ℤ) ^ i) =
          (bB7 : ℤ) * pkL (cut M l) by
        rw [← i, mul_sum]
        exact sum_congr rfl fun _ _ => by ring]
      simp only [dig, cf, cut, pkL, pk4, V7.dv, lw]
      norm_num
      ring

theorem dig_n : ∀ (M : ℕ) (l : List V7),
    ∑ i ∈ range (7 * M), ((lw i : ℤ) * (dig l i / (dD : ℤ))).natAbs = nL (cut M l)
  | 0, _ => by simp [cut, nL]
  | M + 1, [] => by
      have i := dig_n M []
      simp only [dig_nil, Int.zero_ediv, mul_zero, Int.natAbs_zero, sum_const_zero] at *
      simp only [cut, nL, List.map_cons, List.sum_cons, V7.dv, V7.z, V4.n, Int.zero_ediv, Int.natAbs_zero] at *
      omega
  | M + 1, h :: l => by
      have i := dig_n M l
      rw [blk]
      simp only [dig_cons, lw_7, i]
      simp only [dig, cf, cut, nL, List.map_cons, List.sum_cons, V7.dv, V4.n, lw]
      norm_num

theorem dig_lost : ∀ (M : ℕ) (l : List V7), l.length ≤ M →
    ∑ i ∈ range (7 * M), ((hw i : ℤ) * dig l i).natAbs = lost l
  | _, [], _ => by simp [dig_nil, lost]
  | 0, h :: l, hl => absurd hl (by simp)
  | M + 1, h :: l, hl => by
      have i := dig_lost M l (by simpa using hl)
      rw [blk]
      simp only [dig_cons, hw_7, i]
      simp only [dig, cf, lost, List.map_cons, List.sum_cons, hw]
      norm_num

theorem dig_n7 : ∀ (M : ℕ) (l : List V7), l.length ≤ M →
    ∑ i ∈ range (7 * M), (dig l i).natAbs = nL7 l
  | _, [], _ => by simp [dig_nil, nL7]
  | 0, h :: l, hl => absurd hl (by simp)
  | M + 1, h :: l, hl => by
      have i := dig_n7 M l (by simpa using hl)
      rw [blk]
      simp only [dig_cons, i]
      simp only [dig, cf, nL7, List.map_cons, List.sum_cons, V7.n]
      norm_num

theorem onM_vc (M : ℕ) : onM M = ∑ i ∈ range M, bB7 ^ i := by
  have h2 : 2 ≤ bB7 := by rw [bB7_eq]; unfold bB; norm_num
  exact (Nat.geomSum_eq h2 M).symm

theorem onM_succ (M : ℕ) : onM (M + 1) = 1 + bB7 * onM M := by
  rw [onM_vc, onM_vc, sum_range_succ', mul_sum]
  simp only [pow_succ', pow_zero]
  ring

theorem ofM_eq : ∀ M, ofM M = off M
  | 0 => by
    show off1 * onM 0 = 0
    rw [onM_vc]
    simp
  | M + 1 => by
    have i := ofM_eq M
    show off1 * onM (M + 1) = off1 + bB7 * off M
    rw [onM_succ, ← i]
    show _ = off1 + bB7 * (off1 * onM M)
    ring

theorem on_vc (m : ℕ) (δ : ℕ → ℕ) (h7 : ∀ i, δ (7 + i) = δ i)
    (hm : m = δ 0 + δ 1 * bB + δ 2 * bB ^ 2 + δ 3 * bB ^ 3 + δ 4 * bB ^ 4 + δ 5 * bB ^ 5 + δ 6 * bB ^ 6) :
    ∀ M, Nat.mul m (onM M) = vc (7 * M) δ
  | 0 => by
    show m * onM 0 = _
    rw [onM_vc]
    simp [vc]
  | M + 1 => by
    have i := on_vc m δ h7 hm M
    show m * onM (M + 1) = _
    rw [onM_succ]
    unfold vc
    rw [blk]
    simp only [h7]
    rw [show ∑ i ∈ range (7 * M), δ i * bB ^ (7 + i) = bB7 * vc (7 * M) δ by
      unfold vc
      rw [mul_sum, bB7_eq]
      exact sum_congr rfl fun _ _ => by ring, ← i]
    show _ = _ + bB7 * (m * onM M)
    rw [mul_add, mul_one]
    nth_rewrite 1 [hm]
    ring

theorem m4_vc (M : ℕ) : Nat.mul m4 (onM M) = vc (7 * M) lw :=
  on_vc _ _ lw_7 (by unfold m4 lw; norm_num; ring) M
theorem m3_vc (M : ℕ) : Nat.mul m3 (onM M) = vc (7 * M) hw :=
  on_vc _ _ hw_7 (by unfold m3 hw; norm_num; ring) M

/-- The digit i of the packed row, made ≥ 0. -/
def dgn (l : List V7) (i : ℕ) : ℕ := (dig l i + hH).toNat

theorem dig_lt {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) {i : ℕ} (hi : i < 7 * M) :
    (dig l i).natAbs < hH := by
  refine lt_of_le_of_lt ?_ hn
  rw [← dig_n7 M l hl]
  exact single_le_sum (f := fun i => (dig l i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)

theorem dgn_eq {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) {i : ℕ} (hi : i < 7 * M) :
    ((dgn l i : ℕ) : ℤ) = dig l i + hH ∧ dgn l i < bB := by
  have a := dig_lt hl hn hi
  have b := bB_eq
  unfold dgn
  omega

theorem T_vc {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) {T : ℕ}
    (hT : (T : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)) : T = vc (7 * M) (dgn l) := by
  have o : off M = vc (7 * M) fun _ => hH := by
    rw [← ofM_eq]
    have a : onM M * 1 = onM M := mul_one _
    have h := on_vc (1 + bB + bB ^ 2 + bB ^ 3 + bB ^ 4 + bB ^ 5 + bB ^ 6) (fun _ => 1) (fun _ => rfl) (by ring) M
    have e : ofM M = Nat.mul hH (Nat.mul (1 + bB + bB ^ 2 + bB ^ 3 + bB ^ 4 + bB ^ 5 + bB ^ 6) (onM M)) := by
      show off1 * onM M = hH * (_ * onM M)
      unfold off1
      ring
    rw [e, h, vc_mul]
    simp only [mul_one]
  have : (T : ℤ) = ((vc (7 * M) (dgn l) : ℕ) : ℤ) := by
    rw [hT, o, ← dig_ev M l hl]
    unfold vc
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [(dgn_eq hl hn (mem_range.1 hi)).1]
    ring
  exact_mod_cast this

theorem land_dD {x : ℕ} (hx : x < bB) : Nat.land x (bB - dD) = dD * (x / dD) := by
  have h := land_high (k := lD) (l := lHD + 1) (x := x) (by
    rw [show lD + (lHD + 1) = lB from rfl, ← bB_two]
    exact hx)
  rw [show lD + (lHD + 1) = lB from rfl, ← bB_two, ← dD_two] at h
  rw [h, mul_comm]

theorem rnd_vc {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) :
    rnd M (vc (7 * M) (dgn l)) = vc (7 * M) fun i => dgn l i / dD * lw i := by
  have dp : 0 < dD := by unfold dD; norm_num
  have db : dD ≤ bB := by unfold dD bB; norm_num
  unfold rnd
  rw [m4_vc, show Nat.sub bB dD = bB - dD from rfl, vc_mul, vc_land (fun i hi => (dgn_eq hl hn hi).2) (fun i hi => by
    rcases lw_01 i with d | d <;> rw [d] <;> omega), shr_eq, ← dD_two,
    ← vc_div dp (fun i => dgn l i / dD * lw i)]
  congr 1
  refine vc_congr fun i hi => ?_
  rcases lw_01 i with d | d
  · rw [d]
    simp only [mul_zero]
    exact Nat.and_zero _
  · rw [d, mul_one, mul_one]
    exact land_dD (dgn_eq hl hn hi).2

theorem dgn_div {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) {i : ℕ} (hi : i < 7 * M) :
    ((dgn l i / dD : ℕ) : ℤ) = dig l i / (dD : ℤ) + hD := by
  have d0 : (dD : ℤ) ≠ 0 := by unfold dD; norm_num
  rw [Int.natCast_div, (dgn_eq hl hn hi).1, hH_eq, Int.add_mul_ediv_left _ _ d0]

theorem hi_ok {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) :
    hiS M (vc (7 * M) (dgn l)) = lost l := by
  have bh : bB = 2 * hH := by exact_mod_cast bB_eq
  have h4 : 4 ≤ hH := by unfold hH; norm_num
  have key : ∀ i < 7 * M, ((dgn l i * hw i : ℕ) : ℤ) - hH * hw i = hw i * dig l i := fun i hi => by
    push_cast
    rw [(dgn_eq hl hn hi).1]
    ring
  have sm : ∑ i ∈ range (7 * M), (((dgn l i * hw i : ℕ) : ℤ) - hH * hw i).natAbs = lost l := by
    rw [← dig_lost M l hl]
    exact sum_congr rfl fun i hi => by rw [key i (mem_range.1 hi)]
  have le : lost l ≤ nL7 l := by
    rw [← dig_lost M l hl, ← dig_n7 M l hl]
    refine sum_le_sum fun i _ => ?_
    rcases hw_01 i with d | d <;> rw [d] <;> simp
  unfold hiS
  simp only []
  rw [m3_vc, show Nat.sub bB 1 = bB - 1 from rfl, vc_mul, vc_land (fun i hi => (dgn_eq hl hn hi).2) (fun i hi => by
    rcases hw_01 i with d | d <;> rw [d] <;> omega), vc_congr (e := fun i => dgn l i * hw i), absS_eq hH_two bh.ge
    (fun i _ => hw_01 i), sm]
  · intro i hi
    have := (dgn_eq hl hn hi).2
    rcases hw_01 i with d | d <;> rw [d] <;> omega
  · rw [sm]
    omega
  · intro i hi
    have := (dgn_eq hl hn hi).2
    rcases hw_01 i with d | d
    · rw [d]
      exact Nat.and_zero _
    · rw [d, mul_one, mul_one]
      show dgn l i &&& (bB - 1) = _
      rw [bB_two, Nat.and_two_pow_sub_one_eq_mod, ← bB_two, Nat.mod_eq_of_lt this]

theorem low_ok {M : ℕ} {l : List V7} (hl : l.length ≤ M) (hn : nL7 l < hH) :
    absS hD lHD (rnd M (vc (7 * M) (dgn l))) (Nat.mul m4 (onM M)) = nL (cut M l) ∧
    Int.subNatNat (rnd M (vc (7 * M) (dgn l))) (Nat.mul hD (Nat.mul m4 (onM M))) = pkL (cut M l) := by
  have bh : bB = 2 * hH := by exact_mod_cast bB_eq
  have hd : hH = dD * hD := by exact_mod_cast hH_eq
  have dp : 0 < dD := by unfold dD; norm_num
  have d2 : 2 * hD ≤ bB := by unfold hD bB; norm_num
  have key : ∀ i < 7 * M, ((dgn l i / dD * lw i : ℕ) : ℤ) - hD * lw i = lw i * (dig l i / (dD : ℤ)) := fun i hi => by
    push_cast
    have := dgn_div hl hn hi
    push_cast at this
    rw [this]
    ring
  have sm : ∑ i ∈ range (7 * M), (((dgn l i / dD * lw i : ℕ) : ℤ) - hD * lw i).natAbs = nL (cut M l) := by
    rw [← dig_n M l]
    exact sum_congr rfl fun i hi => by rw [key i (mem_range.1 hi)]
  have ub : ∀ i < 7 * M, dgn l i / dD < 2 * hD := fun i hi => by
    rw [Nat.div_lt_iff_lt_mul dp]
    have := (dgn_eq hl hn hi).2
    rw [bh, hd] at this
    linarith
  rw [rnd_vc hl hn, m4_vc]
  constructor
  · rw [absS_eq hD_two d2 (fun i _ => lw_01 i), sm]
    · intro i hi
      have := ub i hi
      rcases lw_01 i with d | d <;> rw [d] <;> omega
    · rw [sm]
      have : nL (cut M l) ≤ nL7 l := by
        rw [← dig_n M l, ← dig_n7 M l hl]
        refine sum_le_sum fun i _ => ?_
        have q : (dig l i / (dD : ℤ)).natAbs ≤ (dig l i).natAbs := Int.natAbs_ediv_le_natAbs _ _
        rcases lw_01 i with d | d <;> rw [d] <;> simp [q]
      have h4 : 4 ≤ hH := by unfold hH; norm_num
      omega
  · rw [Int.subNatNat_eq_coe, vc_mul, ← dig_cut]
    unfold vc
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := key i (mem_range.1 hi)
    push_cast at this
    rw [← this]
    ring

/-- `mkN` finds the same row as `mkS`. -/
theorem mkN_eq {M : ℕ} (l : List V7) (hl : l.length ≤ M) (hn : nL7 l < hH) {T : ℕ}
    (hT : (T : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)) (e : ℕ) :
    mkN M T e = mkS M (eL7 (bB7 : ℤ) (bB : ℤ) l) e := by
  obtain ⟨d1, d2, d3⟩ := dec_ok M l T hl hn hT
  have v := T_vc hl hn hT
  have a := hi_ok hl hn
  obtain ⟨b, c⟩ := low_ok hl hn
  rw [← v] at a b c
  have t : (eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)).toNat = T := by rw [← hT, Int.toNat_natCast]
  unfold mkN mkS
  simp only []
  rw [t, a, b, c, d1, d2, d3]
  congr 1
  show (lost l + (4 * M * dD + e)) / dD + 1 = _
  rw [add_assoc]

theorem off_lt : ∀ M : ℕ, ∀ l : List V7, l.length ≤ M → nL7 l < hH →
    eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ) < (bB7 : ℤ) ^ M := by
  intro M l hl hn
  have h : (((eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)).toNat : ℕ) : ℤ) = _ := Int.toNat_of_nonneg (off_nn M l hl hn)
  rw [← h, T_vc hl hn h]
  have := vc_lt (L := 7 * M) (d := dgn l) fun i hi => (dgn_eq hl hn hi).2
  rw [pow_mul, ← bB7_eq] at this
  exact_mod_cast this

theorem mkR_eq {M : ℕ} (l : List V7) (hl : l.length ≤ M) (hn : nL7 l < hH) (e : ℕ) :
    mkR M (eL7 (bB7 : ℤ) (bB : ℤ) l) e = mkS M (eL7 (bB7 : ℤ) (bB : ℤ) l) e := by
  have h : (((eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)).toNat : ℕ) : ℤ) = _ := Int.toNat_of_nonneg (off_nn M l hl hn)
  unfold mkR
  refine mkN_eq l hl hn ?_ e
  rw [lo_eq, ← bB7_two, ofM_eq]
  show (((eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)).toNat % bB7 ^ M : ℕ) : ℤ) = _
  rw [Nat.mod_eq_of_lt]
  · exact h
  · have := off_lt M l hl hn
    rw [← h] at this
    exact_mod_cast this

/-- **`mkR` is correct**: N is the packed form of an exact row l; p is close to its value. -/
theorem mkR_ok {M : ℕ} {P : ℤ} {e : ℕ} (l : List V7) (hl : l.length ≤ M) (hn : nL7 l < hH)
    (hP : P = eL7 (bB7 : ℤ) (bB : ℤ) l) :
    (mkR M P e).Ok M ∧ ∀ {A : Type*} [CommRing A] {x v : A} {N : A → ℝ}, Size x v N → ∀ p : A,
      N ((dD : A) * p - eL7 x v l) ≤ e →
      N (p - eL x v (mkR M P e).F) ≤ (mkR M P e).e := by
  rw [hP, mkR_eq l hl hn]
  exact mkS_ok l hl hn rfl

end FHTZeros.TM
