import FHTZeros.Program

/-!
# All rows of a product at once

A series is a list of rows. `mulW` finds the rows of a product of two series as the digits of one product of two
large numbers. `mulW_row` says that these are the rows Σ f_i h_(r−i); `tlQ_ok` bounds the terms that are left out.
-/

namespace FHTZeros.TM
open Finset
set_option linter.unusedVariables false

/-! ### Digits of a sum, products of sums -/

theorem dgt {Z : ℕ} (hZ : 0 < Z) : ∀ (K : ℕ) (c : ℕ → ℤ) (W : ℕ) (q : ℤ),
    (W : ℤ) = ∑ r ∈ range K, c r * (Z : ℤ) ^ r + (Z : ℤ) ^ K * q → (∀ r < K, 0 ≤ c r ∧ c r < Z) →
    ∀ r < K, ∃ t : ℤ, ((W / Z ^ r : ℕ) : ℤ) = c r + Z * t
  | 0, _, _, _, _, _, r, hr => absurd hr (by simp)
  | K + 1, c, W, q, e, h, r, hr => by
      have z0 : (Z : ℤ) ≠ 0 := by exact_mod_cast hZ.ne'
      have e' : (W : ℤ) = c 0 + Z * (∑ r ∈ range K, c (r + 1) * (Z : ℤ) ^ r + (Z : ℤ) ^ K * q) := by
        rw [e, sum_range_succ', mul_add, mul_sum, sum_congr rfl fun i _ =>
          (show c (i + 1) * (Z : ℤ) ^ (i + 1) = Z * (c (i + 1) * (Z : ℤ) ^ i) by ring)]
        ring
      cases r with
      | zero => exact ⟨_, by rw [pow_zero, Nat.div_one]; exact e'⟩
      | succ r =>
        have d : ((W / Z : ℕ) : ℤ) = ∑ r ∈ range K, c (r + 1) * (Z : ℤ) ^ r + (Z : ℤ) ^ K * q := by
          rw [Int.natCast_div, e', Int.add_mul_ediv_left _ _ z0,
            Int.ediv_eq_zero_of_lt (h 0 (by omega)).1 (h 0 (by omega)).2, zero_add]
        obtain ⟨t, ht⟩ := dgt hZ K (fun i => c (i + 1)) (W / Z) q d (fun i hi => h (i + 1) (by omega)) r (by omega)
        refine ⟨t, ?_⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact ht

theorem conv {A : Type*} [CommSemiring A] (a b : ℕ → A) (z : A) (K : ℕ) (ha : ∀ i, K ≤ i → a i = 0)
    (hb : ∀ i, K ≤ i → b i = 0) : (∑ i ∈ range K, a i * z ^ i) * (∑ i ∈ range K, b i * z ^ i) =
      ∑ r ∈ range (2 * K), (∑ i ∈ range (r + 1), a i * b (r - i)) * z ^ r := by
  have f := sum_range_diag_flip (2 * K) fun i k => a i * z ^ i * (b k * z ^ k)
  have e1 : ∑ r ∈ range (2 * K), (∑ i ∈ range (r + 1), a i * b (r - i)) * z ^ r =
      ∑ m ∈ range (2 * K), ∑ k ∈ range (m + 1), a k * z ^ k * (b (m - k) * z ^ (m - k)) := by
    refine sum_congr rfl fun r _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have : i ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show z ^ r = z ^ i * z ^ (r - i) by rw [← pow_add]; congr 1; omega]
    ring
  rw [e1, f, sum_mul]
  have e2 : ∀ i < K, ∑ k ∈ range (2 * K - i), a i * z ^ i * (b k * z ^ k) =
      a i * z ^ i * ∑ k ∈ range K, b k * z ^ k := fun i hi => by
    rw [mul_sum]
    refine (sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [hb k (by simpa using hk)]
    simp
  rw [← sum_congr rfl fun i hi => e2 i (mem_range.1 hi)]
  refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [ha i (by simpa using hi)]
  simp

/-! ### Rows in one number -/

/-- 2^(`sM` `jM`) -/
def zZ : ℕ := 2 ^ sM jM
theorem zZ_eq : zZ = bB7 ^ jM := (bB7_two jM).symm
theorem zZ_pos : 0 < zZ := by unfold zZ; positivity

theorem shl_eq (x k : ℕ) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
theorem shl_z (x : ℕ) : Nat.shiftLeft x (sM jM) = x * zZ := shl_eq x (sM jM)
theorem shr_z (x : ℕ) : Nat.shiftRight x (sM jM) = x / zZ := shr_eq x (sM jM)
theorem pow_aux (a k : ℕ) : Nat.pow 2 (Nat.mul a k) = (2 ^ a) ^ k := by
  rw [← pow_mul]
  rfl
theorem onZ_aux (a k : ℕ) : Nat.div (Nat.sub (Nat.pow 2 (Nat.mul a k)) 1) (Nat.sub (Nat.pow 2 a) 1) =
    ((2 ^ a) ^ k - 1) / (2 ^ a - 1) := by
  rw [pow_aux]
  rfl
theorem onZ_def (k : ℕ) : onZ k = (zZ ^ k - 1) / (zZ - 1) := by
  unfold onZ zZ
  exact onZ_aux (sM jM) k
attribute [local irreducible] zZ sM off

theorem rget_nil (i : ℕ) : rget [] i = Row.zero := by cases i <;> rfl

theorem pkQ_eq (o : ℕ) : ∀ (K : ℕ) (l : List Row), (∀ i, 0 ≤ (rget l i).P + (o : ℕ)) →
    ((pkQ o K l : ℕ) : ℤ) = ∑ i ∈ range K, ((rget l i).P + (o : ℕ)) * (zZ : ℤ) ^ i
  | 0, _, _ => by simp [pkQ]
  | K + 1, [], h => by
      have i := pkQ_eq o K [] h
      show ((o + Nat.shiftLeft (pkQ o K []) (sM jM) : ℕ) : ℤ) = _
      rw [shl_z, sum_range_succ']
      push_cast at i ⊢
      rw [i, sum_mul]
      simp only [rget_nil, Row.zero]
      rw [add_comm]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · ring
  | K + 1, r :: l, h => by
      have i := pkQ_eq o K l fun i => h (i + 1)
      have h0 : 0 ≤ r.P + (o : ℕ) := h 0
      show (((r.P + (o : ℕ)).toNat + Nat.shiftLeft (pkQ o K l) (sM jM) : ℕ) : ℤ) = _
      rw [shl_z, sum_range_succ', Nat.cast_add, Int.toNat_of_nonneg h0, Nat.cast_mul, i, sum_mul, add_comm]
      simp only [rget]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · ring

theorem pkn_eq : ∀ (K : ℕ) (l : List Row), l.length ≤ K → pkn l = ∑ i ∈ range K, (rget l i).n * bB ^ i
  | K, [], _ => by simp [pkn, rget_nil, Row.zero]
  | 0, r :: l, h => absurd h (by simp)
  | K + 1, r :: l, h => by
      have i := pkn_eq K l (by simpa using h)
      show r.n + Nat.shiftLeft (pkn l) lB = _
      rw [shl_eq, sum_range_succ', i, sum_mul, ← bB_two, add_comm]
      simp only [rget, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun _ _ => by ring

theorem pke_eq : ∀ (K : ℕ) (l : List Row), l.length ≤ K → pke l = ∑ i ∈ range K, (rget l i).e * bB ^ i
  | K, [], _ => by simp [pke, rget_nil, Row.zero]
  | 0, r :: l, h => absurd h (by simp)
  | K + 1, r :: l, h => by
      have i := pke_eq K l (by simpa using h)
      show r.e + Nat.shiftLeft (pke l) lB = _
      rw [shl_eq, sum_range_succ', i, sum_mul, ← bB_two, add_comm]
      simp only [rget, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun _ _ => by ring

theorem onZ_eq (k : ℕ) : onZ k = ∑ i ∈ range k, zZ ^ i := by
  have h2 : 2 ≤ zZ := by
    rw [zZ_eq]
    calc 2 ≤ bB7 ^ 1 := by rw [bB7_eq]; unfold bB; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by rw [bB7_eq]; unfold bB; norm_num) (by unfold jM; norm_num)
  have := Nat.geomSum_eq h2 k
  rw [this, onZ_def]

theorem cvP_1 (f h : List Row) (r : ℕ) : ∀ k, (cvP f h r k).1 = ∑ i ∈ range (k + 1), (rget f i).P * (rget h (r - i)).P
  | 0 => by simp [cvP]
  | k + 1 => by
      rw [sum_range_succ, ← cvP_1 f h r k]
      exact add_comm _ _
theorem cvP_2 (f h : List Row) (r : ℕ) : ∀ k, (cvP f h r k).2.1 = ∑ i ∈ range (k + 1), erm (rget f i) (rget h (r - i))
  | 0 => by simp [cvP]
  | k + 1 => by
      rw [sum_range_succ, ← cvP_2 f h r k]
      exact add_comm _ _
theorem cvP_3 (f h : List Row) (r : ℕ) : ∀ k, (cvP f h r k).2.2 = ∑ i ∈ range (k + 1), (rget f i).n * (rget h (r - i)).n
  | 0 => by simp [cvP]
  | k + 1 => by
      rw [sum_range_succ, ← cvP_3 f h r k]
      exact add_comm _ _

/-- Size of a row with its error. -/
def Row.sz (r : Row) : ℕ := r.n + r.e

theorem szR_ge : ∀ (l : List Row) (K : ℕ), ∑ k ∈ range K, (rget l k).sz ≤ szR l
  | [], K => by simp [rget_nil, Row.sz, Row.zero, szR]
  | a :: l, 0 => by simp
  | a :: l, K + 1 => by
      rw [sum_range_succ']
      have h := szR_ge l K
      show ∑ k ∈ range K, (rget l k).sz + (a.n + a.e) ≤ a.n + a.e + szR l
      omega

/-- The sizes of the products in one row are small. -/
theorem cv_sz (f h : List Row) (r : ℕ) :
    ∑ i ∈ range (r + 1), (rget f i).sz * (rget h (r - i)).sz ≤ szR f * szR h := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (szR_ge f (r + 1)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  exact (single_le_sum (f := fun k => (rget h k).sz) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_self _))).trans (szR_ge h _)

theorem rget_mulW : ∀ (k r W E i : ℕ), i < k → rget (mulW k r W E) i =
    mkN (r + i + 1) (lo (sM (r + i + 1)) (W / zZ ^ i)) (lo lB (E / bB ^ i))
  | 0, _, _, _, _, h => absurd h (by simp)
  | k + 1, r, W, E, 0, _ => by simp [mulW, rget]
  | k + 1, r, W, E, i + 1, h => by
      have := rget_mulW k (r + 1) (Nat.shiftRight W (sM jM)) (Nat.shiftRight E lB) i (by omega)
      show rget (mulW k (r + 1) _ _) i = _
      rw [this, shr_z, shr_eq, ← bB_two, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, pow_succ', pow_succ',
        show r + 1 + i + 1 = r + (i + 1) + 1 by ring]

theorem len_mulW : ∀ (k r W E : ℕ), (mulW k r W E).length = k
  | 0, _, _, _ => rfl
  | k + 1, r, W, E => by simp [mulW, len_mulW k]

theorem off_split (a b : ℕ) : off (a + b) = off a + bB7 ^ a * off b := by
  induction a with
  | zero => simp [off]
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by ring]
    simp only [off]
    rw [ih]
    ring

/-- What is needed to know about a row: it has a packed exact row. -/
def Pk (M b : ℕ) (P : ℤ) : Prop := ∃ l : List V7, l.length ≤ M ∧ nL7 l ≤ b ∧ P = eL7 (bB7 : ℤ) (bB : ℤ) l

theorem Pk.pos {M b : ℕ} {P : ℤ} (h : Pk M b P) (hb : b < hH) : 0 ≤ P + (off M : ℕ) ∧ P + (off M : ℕ) < (bB7 : ℤ) ^ M := by
  obtain ⟨l, h1, h2, h3⟩ := h
  rw [h3]
  exact ⟨off_nn M l h1 (h2.trans_lt hb), off_lt M l h1 (h2.trans_lt hb)⟩

theorem Pk.mono {M M' b b' : ℕ} {P : ℤ} (h : Pk M b P) (hM : M ≤ M') (hb : b ≤ b') : Pk M' b' P := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hM, h2.trans hb, h3⟩

theorem Row.Ok.pk {r : Row} {M : ℕ} (h : r.Ok M) : Pk M r.n r.P := by
  refine ⟨r.F.map fun w => ⟨w.a, w.b, w.c, w.d, 0, 0, 0⟩, by rw [List.length_map]; exact h.l, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h.n
    unfold nL7 nL
    rw [List.map_map]
    congr 2
  · rw [h.P, pkL_ev]
    induction r.F with
    | nil => rfl
    | cons w l ih =>
      simp only [eL, List.map_cons, eL7, ih, ev4, ev7]
      push_cast
      ring

theorem sum_lt {Z : ℕ} (K : ℕ) (c : ℕ → ℤ) (h : ∀ r < K, 0 ≤ c r ∧ c r < Z) :
    0 ≤ ∑ i ∈ range K, c i * (Z : ℤ) ^ i ∧ ∑ i ∈ range K, c i * (Z : ℤ) ^ i ≤ (Z : ℤ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨a, b⟩ := ih fun r hr => h r (by omega)
    obtain ⟨c0, c1⟩ := h K (by omega)
    have z : (0 : ℤ) ≤ (Z : ℤ) ^ K := by positivity
    rw [sum_range_succ, pow_succ]
    have d := mul_nonneg c0 z
    have e := mul_le_mul_of_nonneg_right (by omega : c K + 1 ≤ Z) z
    constructor <;> linarith

/-- The packed product, with an offset in each row. -/
theorem mulQ_eq (f h : List Row) (lf : f.length ≤ jJ) (lh : h.length ≤ jJ)
    (kf : ∀ i < jJ, 0 ≤ (rget f i).P + (off jM : ℕ) ∧ (rget f i).P + (off jM : ℕ) < (zZ : ℤ))
    (kh : ∀ i < jJ, 0 ≤ (rget h i).P + (off jM : ℕ) ∧ (rget h i).P + (off jM : ℕ) < (zZ : ℤ)) :
    ∃ q : ℤ, ((mulQ (pkQ (off jM) jJ f) (pkQ (off jM) jJ h) : ℕ) : ℤ) =
      ∑ r ∈ range jM, ((cvP f h r r).1 + (off jM : ℕ)) * (zZ : ℤ) ^ r + (zZ : ℤ) ^ jM * q := by
  have zf : ∀ i, jJ ≤ i → (rget f i).P = 0 := fun i hi => by rw [rget_ge f i (lf.trans hi)]; rfl
  have zh : ∀ i, jJ ≤ i → (rget h i).P = 0 := fun i hi => by rw [rget_ge h i (lh.trans hi)]; rfl
  have po : ∀ {l : List Row}, l.length ≤ jJ → (∀ i < jJ, 0 ≤ (rget l i).P + (off jM : ℕ) ∧
      (rget l i).P + (off jM : ℕ) < (zZ : ℤ)) → ∀ i, 0 ≤ (rget l i).P + (off jM : ℕ) := by
    intro l ll k i
    by_cases c : i < jJ
    · exact (k i c).1
    · rw [rget_ge l i (by omega)]
      show 0 ≤ 0 + _
      rw [zero_add]
      exact Nat.cast_nonneg _
  obtain ⟨F, hF⟩ : ∃ F, F = pkQ (off jM) jJ f := ⟨_, rfl⟩
  obtain ⟨H, hH'⟩ : ∃ H, H = pkQ (off jM) jJ h := ⟨_, rfl⟩
  have F1 := pkQ_eq (off jM) jJ f (po lf kf)
  have H1 := pkQ_eq (off jM) jJ h (po lh kh)
  have F2 := sum_lt jJ _ kf
  have H2 := sum_lt jJ _ kh
  have Oz : (((off jM * onZ jJ : ℕ)) : ℤ) = ∑ i ∈ range jJ, ((off jM : ℕ) : ℤ) * (zZ : ℤ) ^ i := by
    rw [onZ_eq, ← mul_sum]
    push_cast
    rfl
  have oz : ((off jM : ℕ) : ℤ) < zZ := by
    have := (show Pk jM 0 0 from ⟨[], by simp, by simp [nL7], rfl⟩).pos (by unfold hH; norm_num)
    rw [zero_add] at this
    rw [zZ_eq]
    exact_mod_cast this.2
  have O2 := sum_lt (Z := zZ) jJ (fun _ => ((off jM : ℕ) : ℤ)) fun _ _ => ⟨Nat.cast_nonneg _, oz⟩
  rw [← F1, ← hF] at F2
  rw [← H1, ← hH'] at H2
  rw [← Oz] at O2
  obtain ⟨O, hO⟩ : ∃ O, O = off jM * onZ jJ := ⟨_, rfl⟩
  rw [← hO] at O2 Oz
  have C := conv (fun i => (rget f i).P) (fun i => (rget h i).P) (zZ : ℤ) jJ zf zh
  have FO : (F : ℤ) - O = ∑ i ∈ range jJ, (rget f i).P * (zZ : ℤ) ^ i := by
    rw [hF, F1, Oz, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have HO : (H : ℤ) - O = ∑ i ∈ range jJ, (rget h i).P * (zZ : ℤ) ^ i := by
    rw [hH', H1, Oz, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← FO, ← HO] at C
  have def' : mulQ F H = F * H + O * O + (off jM * onZ jM + zZ ^ (2 * jJ)) - O * (F + H) := by
    rw [hO, show zZ ^ (2 * jJ) = Nat.pow 2 (Nat.mul (sM jM) (Nat.mul 2 jJ)) by rw [pow_aux]; unfold zZ; rfl]
    rfl
  have le : O * (F + H) ≤ F * H + O * O + (off jM * onZ jM + zZ ^ (2 * jJ)) := by
    have : (O * (F + H) : ℤ) ≤ F * H + O * O + (off jM * onZ jM + (zZ : ℤ) ^ (2 * jJ)) := by
      have p : (0 : ℤ) ≤ (off jM : ℤ) * onZ jM := by positivity
      have a1 : |(F : ℤ) - O| ≤ (zZ : ℤ) ^ jJ := by rw [abs_le]; constructor <;> linarith [F2.1, F2.2, O2.1, O2.2]
      have a2 : |(H : ℤ) - O| ≤ (zZ : ℤ) ^ jJ := by rw [abs_le]; constructor <;> linarith [H2.1, H2.2, O2.1, O2.2]
      have a3 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      rw [← abs_mul, ← pow_add, ← two_mul] at a3
      have := neg_abs_le (((F : ℤ) - O) * ((H : ℤ) - O))
      nlinarith
    exact_mod_cast this
  have J2 : 2 * jJ = jM + (2 * jJ - jM) := by unfold jJ jM; norm_num
  refine ⟨∑ k ∈ range (2 * jJ - jM), (cvP f h (jM + k) (jM + k)).1 * (zZ : ℤ) ^ k + (zZ : ℤ) ^ (2 * jJ - jM), ?_⟩
  rw [← hF, ← hH', def', Nat.cast_sub le]
  have e1 : ∑ r ∈ range (2 * jJ), (∑ i ∈ range (r + 1), (rget f i).P * (rget h (r - i)).P) * (zZ : ℤ) ^ r =
      ∑ r ∈ range jM, (cvP f h r r).1 * (zZ : ℤ) ^ r +
      (zZ : ℤ) ^ jM * ∑ k ∈ range (2 * jJ - jM), (cvP f h (jM + k) (jM + k)).1 * (zZ : ℤ) ^ k := by
    rw [J2, sum_range_add, mul_sum, ← J2]
    congr 1
    · exact sum_congr rfl fun r _ => by rw [cvP_1]
    · refine sum_congr rfl fun r _ => ?_
      rw [cvP_1, pow_add]
      ring
  rw [e1] at C
  have e2 : ((onZ jM : ℕ) : ℤ) = ∑ r ∈ range jM, (zZ : ℤ) ^ r := by
    rw [onZ_eq]
    push_cast
    rfl
  have e3 : ((zZ : ℤ) ^ (2 * jJ)) = (zZ : ℤ) ^ jM * (zZ : ℤ) ^ (2 * jJ - jM) := by rw [← pow_add, ← J2]
  have e4 : ∑ r ∈ range jM, ((cvP f h r r).1 + (off jM : ℕ)) * (zZ : ℤ) ^ r =
      ∑ r ∈ range jM, (cvP f h r r).1 * (zZ : ℤ) ^ r + (off jM : ℕ) * ∑ r ∈ range jM, (zZ : ℤ) ^ r := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e4]
  push_cast
  rw [e2, e3]
  linear_combination C

theorem sz_z {l : List Row} {i : ℕ} (h : l.length ≤ i) : (rget l i).n = 0 ∧ (rget l i).e = 0 ∧ (rget l i).sz = 0 := by
  rw [rget_ge l i h]
  exact ⟨rfl, rfl, rfl⟩

/-- The errors. -/
theorem mulE_eq (f h : List Row) (lf : f.length ≤ jJ) (lh : h.length ≤ jJ) :
    ((mulE (pkn f) (pke f) (pkn h) (pke h) : ℕ) : ℤ) = ∑ r ∈ range (2 * jJ), ((cvP f h r r).2.1 : ℤ) * (bB : ℤ) ^ r +
      (bB : ℤ) ^ (2 * jJ) * 0 := by
  have a := conv (fun i => (rget f i).n) (fun i => (rget h i).e) bB jJ (fun i hi => (sz_z (lf.trans hi)).1)
    fun i hi => (sz_z (lh.trans hi)).2.1
  have b := conv (fun i => (rget f i).e) (fun i => (rget h i).n + (rget h i).e) bB jJ
    (fun i hi => (sz_z (lf.trans hi)).2.1) fun i hi => (sz_z (lh.trans hi)).2.2
  have c : ∑ i ∈ range jJ, ((rget h i).n + (rget h i).e) * bB ^ i = pkn h + pke h := by
    rw [pkn_eq jJ h lh, pke_eq jJ h lh, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [c, ← pke_eq jJ f lf] at b
  rw [← pkn_eq jJ f lf, ← pke_eq jJ h lh] at a
  have : mulE (pkn f) (pke f) (pkn h) (pke h) = ∑ r ∈ range (2 * jJ), (cvP f h r r).2.1 * bB ^ r := by
    show pkn f * pke h + pke f * (pkn h + pke h) = _
    rw [a, b, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [cvP_2, ← add_mul, ← sum_add_distrib]
    rfl
  rw [this]
  push_cast
  ring

/-- **The rows of a product.** -/
theorem mulW_row (f h : List Row) (lf : f.length ≤ jJ) (lh : h.length ≤ jJ) (kf : ∀ i, (rget f i).Ok (i + 1))
    (kh : ∀ i, (rget h i).Ok (i + 1)) (sz : (szR f + 1) * (szR h + 1) < hH)
    (C : ∀ r < jM, Pk (r + 1) (cvP f h r r).2.2 (cvP f h r r).1) {r : ℕ} (hr : r < jM) :
    (cvP f h r r).2.2 < hH ∧ ∃ T : ℕ, (T : ℤ) = (cvP f h r r).1 + (off (r + 1) : ℕ) ∧
      rget (mulW jM 0 (mulQ (pkQ (off jM) jJ f) (pkQ (off jM) jJ h)) (mulE (pkn f) (pke f) (pkn h) (pke h))) r =
        mkN (r + 1) T (cvP f h r r).2.1 := by
  have JM : jJ ≤ jM := by unfold jJ jM; norm_num
  have sf : szR f < hH := by nlinarith
  have sh : szR h < hH := by nlinarith
  have s2 : szR f * szR h < hH := by nlinarith
  have one : ∀ {l : List Row}, (∀ i, (rget l i).Ok (i + 1)) → szR l < hH → ∀ i < jJ,
      0 ≤ (rget l i).P + (off jM : ℕ) ∧ (rget l i).P + (off jM : ℕ) < (zZ : ℤ) := by
    intro l k s i hi
    have := ((k i).pk.mono (by omega : i + 1 ≤ jM) le_rfl).pos (lt_of_le_of_lt ?_ s)
    · rw [zZ_eq]
      exact_mod_cast this
    · exact ((Nat.le_add_right _ _).trans (single_le_sum (f := fun k => (rget l k).sz) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (Nat.lt_succ_self i)))).trans (szR_ge l _)
  have c3 : ∀ r, (cvP f h r r).2.2 < hH := fun r => by
    rw [cvP_3]
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) ((cv_sz f h r).trans_lt s2)
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have c2 : ∀ r, (cvP f h r r).2.1 < bB := fun r => by
    rw [cvP_2]
    have b2 : hH < bB := by unfold hH bB; norm_num
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) (((cv_sz f h r).trans_lt s2).trans b2)
    unfold erm Row.sz
    nlinarith
  refine ⟨c3 r, ?_⟩
  obtain ⟨q, hq⟩ := mulQ_eq f h lf lh (one kf sf) (one kh sh)
  obtain ⟨t, ht⟩ := dgt zZ_pos jM _ _ q hq (fun r hr => by
    have := ((C r hr).mono (by omega : r + 1 ≤ jM) le_rfl).pos (c3 r)
    rw [zZ_eq]
    exact_mod_cast this) r hr
  obtain ⟨t', ht'⟩ := dgt bB_pos (2 * jJ) _ _ 0 (mulE_eq f h lf lh) (fun r _ =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast c2 r⟩) r (by unfold jJ jM at *; omega)
  rw [rget_mulW jM 0 _ _ r hr, zero_add]
  refine ⟨lo (sM (r + 1)) (mulQ (pkQ (off jM) jJ f) (pkQ (off jM) jJ h) / zZ ^ r), ?_, ?_⟩
  rotate_left
  · have e : lo lB (mulE (pkn f) (pke f) (pkn h) (pke h) / bB ^ r) = (cvP f h r r).2.1 := by
      rw [lo_eq, ← bB_two]
      have : ((mulE (pkn f) (pke f) (pkn h) (pke h) / bB ^ r % bB : ℕ) : ℤ) = ((cvP f h r r).2.1 : ℕ) := by
        rw [Int.natCast_mod, ht', Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
          (by exact_mod_cast c2 r)]
      exact_mod_cast this
    rw [e]
  · rw [lo_eq, ← bB7_two, Int.natCast_mod, ht]
    have p := (C r hr).pos (c3 r)
    have o : off jM = off (r + 1) + bB7 ^ (r + 1) * off (jM - (r + 1)) := by
      rw [← off_split]
      congr 1
      omega
    have z : zZ = bB7 ^ (r + 1) * bB7 ^ (jM - (r + 1)) := by
      rw [zZ_eq, ← pow_add]
      congr 1
      omega
    rw [show ((cvP f h r r).1 + (off jM : ℕ) + (zZ : ℤ) * t) = ((cvP f h r r).1 + (off (r + 1) : ℕ)) +
      ((bB7 ^ (r + 1) : ℕ) : ℤ) * (off (jM - (r + 1)) + (bB7 ^ (jM - (r + 1)) : ℕ) * t) by
        rw [o, z]
        push_cast
        ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt p.1 (by exact_mod_cast p.2)]

/-- The terms that are left out. -/
theorem tlQ_ok (f h : List Row) (lf : f.length ≤ jJ) (lh : h.length ≤ jJ) (sz : szR f * szR h < hH) :
    ∑ i ∈ range jM, ∑ k ∈ range i, (rget f i).sz * (rget h (jM - i + k)).sz =
      tlQ (pkn f + pke f) (pkn h + pke h) := by
  have JM : jJ ≤ jM := by unfold jJ jM; norm_num
  have J2 : 2 * jJ = jM + (2 * jJ - jM) := by unfold jJ jM; norm_num
  have b2 : hH < bB - 1 := by unfold hH bB; norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, s = fun r => ∑ i ∈ range (r + 1), (rget f i).sz * (rget h (r - i)).sz := ⟨_, rfl⟩
  have cs : ∀ z : ℕ, (∑ i ∈ range jJ, (rget f i).sz * z ^ i) * (∑ i ∈ range jJ, (rget h i).sz * z ^ i) =
      ∑ r ∈ range (2 * jJ), s r * z ^ r := fun z => by
    rw [hs]
    exact conv _ _ z jJ (fun i hi => (sz_z (lf.trans hi)).2.2) fun i hi => (sz_z (lh.trans hi)).2.2
  have tot : ∑ r ∈ range (2 * jJ), s r < hH := by
    have := cs 1
    simp only [one_pow, mul_one] at this
    rw [← this]
    exact (Nat.mul_le_mul (szR_ge f _) (szR_ge h _)).trans_lt sz
  have pk : ∀ {l : List Row}, l.length ≤ jJ → pkn l + pke l = ∑ i ∈ range jJ, (rget l i).sz * bB ^ i := by
    intro l ll
    rw [pkn_eq jJ l ll, pke_eq jJ l ll, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold Row.sz; ring
  have small : ∀ r < 2 * jJ, s r < bB := fun r hr =>
    ((single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_range.2 hr)).trans_lt tot).trans (by omega)
  have high : tlQ (pkn f + pke f) (pkn h + pke h) = ∑ k ∈ range (2 * jJ - jM), s (jM + k) := by
    show Nat.mod (Nat.shiftRight ((pkn f + pke f) * (pkn h + pke h)) (Nat.mul lB jM)) _ = _
    rw [shr_eq, show 2 ^ (Nat.mul lB jM) = bB ^ jM by rw [bB_two, ← pow_mul, Nat.mul_eq], pk lf, pk lh, cs, J2, sum_range_add, ← J2,
      show ∑ x ∈ range (2 * jJ - jM), s (jM + x) * bB ^ (jM + x) = bB ^ jM * vc (2 * jJ - jM) fun k => s (jM + k) by
        unfold vc
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by rw [pow_add]; ring, Nat.add_mul_div_left _ _ (pow_pos bB_pos _),
      Nat.div_eq_of_lt (show ∑ x ∈ range jM, s x * bB ^ x < bB ^ jM from vc_lt (d := s) (L := jM) fun i hi => small i (by omega)), zero_add]
    refine vc_mod (lt_of_le_of_lt ?_ (tot.trans b2))
    rw [J2, sum_range_add, ← J2]
    exact Nat.le_add_left _ _
  rw [high]
  -- all pairs, minus the pairs that stay
  have all := cs 1
  simp only [one_pow, mul_one] at all
  rw [J2, sum_range_add] at all
  have ext : ∀ {l : List Row}, l.length ≤ jJ → ∑ i ∈ range jJ, (rget l i).sz = ∑ i ∈ range jM, (rget l i).sz := fun ll =>
    sum_subset (range_subset_range.2 JM) fun i _ hi => (sz_z (ll.trans (by simpa using hi))).2.2
  have fl := sum_range_diag_flip jM fun i k => (rget f i).sz * (rget h k).sz
  rw [ext lf, ext lh, hs, fl, sum_mul] at all
  have sp : ∀ i ∈ range jM, (rget f i).sz * ∑ k ∈ range jM, (rget h k).sz =
      ∑ k ∈ range (jM - i), (rget f i).sz * (rget h k).sz + ∑ k ∈ range i, (rget f i).sz * (rget h (jM - i + k)).sz := by
    intro i hi
    have := mem_range.1 hi
    rw [← mul_sum, ← mul_sum, ← mul_add, ← sum_range_add, show jM - i + i = jM by omega]
  rw [sum_congr rfl sp, sum_add_distrib] at all
  rw [hs]
  exact Nat.add_left_cancel all

end FHTZeros.TM
