import Mathlib
import X2x3.Statement

/-!
# Bits, the change word, and residue criteria

`bitN n i` is bit `i` of `n`; `ech n i` is the change word `e_i(n)` (bit `i` ≠ bit `i-1`, with bit `-1 = 0`).
The key arithmetic fact (`ech_iff`): for `j ≥ 1`, `e_j(n) = 1` iff `n mod 2^(j+1) ∈ [2^(j-1), 3·2^(j-1))`.
Everything else is phrased with signed residues: `fits s a` means `-2^(a-1) ≤ s < 2^(a-1)` (written as
`-2^a ≤ 2s < 2^a`), and a block of zeros of `e(n)` on `[a, w)` is the same as `n ≡ s (mod 2^w)` with `fits s a`.
-/

namespace X2x3
open Finset
def bitN (n i : ℕ) : ℕ := n / 2 ^ i % 2
def ech (n i : ℕ) : Prop := if i = 0 then bitN n 0 = 1 else bitN n i ≠ bitN n (i - 1)
instance (n i : ℕ) : Decidable (ech n i) := by unfold ech; infer_instance
def fits (s : ℤ) (a : ℕ) : Prop := -(2 : ℤ) ^ a ≤ 2 * s ∧ 2 * s < 2 ^ a
def zerosOn (n a w : ℕ) : Prop := ∀ i, a ≤ i → i < w → ¬ ech n i

theorem ech_iff (n j : ℕ) (hj : 1 ≤ j) :
    ech n j ↔ 2 ^ (j - 1) ≤ n % 2 ^ (j + 1) ∧ n % 2 ^ (j + 1) < 3 * 2 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [ech, show k + 1 ≠ 0 from by omega, ite_false, Nat.add_sub_cancel, bitN]
  have hP0 : 0 < 2 ^ k := by positivity
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h4 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  rw [h2, h4]
  set P := 2 ^ k with hP
  have hq := Nat.div_add_mod n P
  set q := n / P
  set r0 := n % P
  have hr0 : r0 < P := Nat.mod_lt _ hP0
  have hn2 : n / (2 * P) = q / 2 := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have hq4 := Nat.div_add_mod q 4
  set c := q / 4
  set d := q % 4
  have hd : d < 4 := Nat.mod_lt _ (by norm_num)
  have hmod : n % (4 * P) = P * d + r0 := by
    have : n = (4 * P) * c + (P * d + r0) := by
      conv_lhs => rw [← hq, ← hq4]
      ring
    rw [this, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by nlinarith)
  rw [hn2, hmod]
  have hq2 : q / 2 % 2 = d / 2 := by omega
  have hq1 : q % 2 = d % 2 := by omega
  rw [hq2, hq1]
  interval_cases d <;> simp <;> omega

theorem ech_zero_of_odd {n : ℕ} (h : n % 2 = 1) : ech n 0 := by
  simp [ech, bitN, h]

theorem natmod_eq {n M : ℕ} {s t : ℤ} (h : (n : ℤ) ≡ s [ZMOD M]) (ht : t ≡ s [ZMOD M])
    (h0 : 0 ≤ t) (h1 : t < M) : ((n % M : ℕ) : ℤ) = t := by
  push_cast
  rw [Int.ModEq] at h ht
  rw [h, ← ht, Int.emod_eq_of_lt h0 h1]

theorem ech_iff_res {n k : ℕ} {t : ℤ} (h : (n : ℤ) ≡ t [ZMOD 2 ^ (k + 2)]) (h0 : 0 ≤ t)
    (h1 : t < 4 * 2 ^ k) : ech n (k + 1) ↔ 2 ^ k ≤ t ∧ t < 3 * 2 ^ k := by
  have h4 : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have hc : ((n % 2 ^ (k + 1 + 1) : ℕ) : ℤ) = t :=
    natmod_eq (M := 2 ^ (k + 2)) (s := t) (t := t) (by exact_mod_cast h) (Int.ModEq.refl t) h0
      (by push_cast; rw [h4]; exact h1)
  rw [ech_iff n (k + 1) (by omega), Nat.add_sub_cancel, ← hc]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · rintro ⟨a, b⟩
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

theorem not_ech_of_fits {n j : ℕ} {s : ℤ} (hj : 1 ≤ j) (h : (n : ℤ) ≡ s [ZMOD 2 ^ (j + 1)])
    (hs : fits s j) : ¬ ech n j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hs1, hs2⟩ := hs
  have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h4 : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have hP : (0 : ℤ) < 2 ^ k := by positivity
  rw [h2] at hs1 hs2
  by_cases hs0 : 0 ≤ s
  · rw [ech_iff_res h hs0 (by omega)]; omega
  · have h' : (n : ℤ) ≡ s + 2 ^ (k + 2) [ZMOD 2 ^ (k + 2)] := by
      refine h.trans ?_
      rw [Int.modEq_iff_dvd]; simp
    have h'' : (n : ℤ) ≡ s + 4 * 2 ^ k [ZMOD 2 ^ (k + 2)] := by rw [← h4]; exact h'
    rw [ech_iff_res h'' (by omega) (by omega)]; omega

theorem ech_of_mid {n j : ℕ} {s : ℤ} (hj : 1 ≤ j) (h : (n : ℤ) ≡ s [ZMOD 2 ^ (j + 1)])
    (h1 : (2 : ℤ) ^ j ≤ 2 * s) (h2 : 2 * s < 3 * 2 ^ j) : ech n j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h2' : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hP : (0 : ℤ) < 2 ^ k := by positivity
  rw [h2'] at h1 h2
  rw [ech_iff_res h (by omega) (by omega)]; omega

theorem modEq_lift {n : ℤ} {s : ℤ} {w : ℕ} (h : n ≡ s [ZMOD 2 ^ w]) :
    n ≡ s [ZMOD 2 ^ (w + 1)] ∨ n ≡ s + 2 ^ w [ZMOD 2 ^ (w + 1)] := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  rcases Int.even_or_odd c with ⟨d, hd⟩ | ⟨d, hd⟩
  · left; rw [Int.modEq_iff_dvd]; exact ⟨d, by rw [hc, hd, pow_succ]; ring⟩
  · right; rw [Int.modEq_iff_dvd]; exact ⟨d + 1, by rw [add_sub_right_comm, hc, hd, pow_succ]; ring⟩

theorem zerosOn_of_fits {n a w : ℕ} {s : ℤ} (ha : 1 ≤ a) (h : (n : ℤ) ≡ s [ZMOD 2 ^ w])
    (hs : fits s a) : zerosOn n a w := by
  intro i hai hiw
  apply not_ech_of_fits (by omega) (h.of_dvd (pow_dvd_pow 2 (by omega)))
  have : (2 : ℤ) ^ a ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hai
  obtain ⟨h1, h2⟩ := hs
  constructor <;> linarith

theorem fits_of_zerosOn {n a w : ℕ} (ha : 1 ≤ a) (haw : a ≤ w) (h : zerosOn n a w) :
    ∃ s : ℤ, (n : ℤ) ≡ s [ZMOD 2 ^ w] ∧ fits s a := by
  induction w, haw using Nat.le_induction with
  | base =>
    have hM : (0 : ℤ) < 2 ^ a := by positivity
    set ρ := (n : ℤ) % 2 ^ a with hρ
    have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ hM.ne'
    have hρ1 : ρ < 2 ^ a := Int.emod_lt_of_pos _ hM
    have hmod : (n : ℤ) ≡ ρ [ZMOD 2 ^ a] := (Int.mod_modEq _ _).symm
    by_cases hc : 2 * ρ < 2 ^ a
    · exact ⟨ρ, hmod, by linarith, hc⟩
    · refine ⟨ρ - 2 ^ a, hmod.trans ?_, by linarith, by linarith⟩
      rw [Int.modEq_iff_dvd]; simp
  | succ w haw ih =>
    obtain ⟨s, hs, hfit⟩ := ih (fun i h1 h2 => h i h1 (by omega))
    rcases modEq_lift hs with h' | h'
    · exact ⟨s, h', hfit⟩
    · exfalso
      apply h w haw (by omega)
      have : (2 : ℤ) ^ a ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) haw
      obtain ⟨h1, h2⟩ := hfit
      apply ech_of_mid (s := s + 2 ^ w) (by omega) h' <;> linarith

theorem ech_size {n : ℕ} (hn : 0 < n) : ech n (Nat.size n) := by
  have hS : 1 ≤ Nat.size n := by
    rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Nat.size_eq_zero] at h0; omega
  have hlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hge : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.mp (by omega)
  rw [ech_iff n _ hS]
  have h2 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  omega

theorem le_size_of_ech {n i : ℕ} (h : ech n i) : i ≤ Nat.size n := by
  by_contra hc
  push Not at hc
  have hlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h1 : 2 ^ Nat.size n ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ech_iff n i (by omega)] at h
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  omega


theorem modEq_three_mul {x : ℕ} {s : ℤ} {M : ℤ} (h : (x : ℤ) ≡ s [ZMOD M]) :
    ((3 * x : ℕ) : ℤ) ≡ 3 * s [ZMOD M] := by
  push_cast; exact h.mul_left 3

/-- (CA ii, bottom of a zero-run) -/
theorem CA_a {x u0 : ℕ} (hx : x % 2 = 1) (hu : 1 ≤ u0) (hz : zerosOn x u0 (u0 + 1))
    (hb : u0 = 1 ∨ ech x (u0 - 1)) : ech (3 * x) u0 := by
  obtain ⟨s, hs, hf⟩ := fits_of_zerosOn hu (by omega) hz
  have hnf : ¬ fits s (u0 - 1) := by
    intro hf'
    by_cases h1 : u0 = 1
    · subst h1
      obtain ⟨a, b⟩ := hf'
      have hs0 : s = 0 := by simp at a b; omega
      subst hs0
      have : (x : ℤ) ≡ 0 [ZMOD 2] := hs.of_dvd (by norm_num)
      rw [Int.ModEq] at this
      omega
    · rcases hb with hb | hb
      · exact h1 hb
      · exact zerosOn_of_fits (by omega) hs hf' (u0 - 1) le_rfl (by omega) hb
  obtain ⟨k, rfl⟩ : ∃ k, u0 = k + 1 := ⟨u0 - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hnf
  unfold fits at hf hnf
  have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h4 : (2 : ℤ) ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  have hP : (0 : ℤ) < 2 ^ k := by positivity
  rw [h2] at hf
  have h3 := modEq_three_mul hs
  by_cases hpos : 2 ^ k ≤ 2 * s
  · apply ech_of_mid (s := 3 * s) (by omega) h3 <;> rw [h2] <;> omega
  · have h3' : ((3 * x : ℕ) : ℤ) ≡ 3 * s + 2 ^ (k + 1 + 1) [ZMOD 2 ^ (k + 1 + 1)] :=
      h3.trans (by rw [Int.modEq_iff_dvd]; simp)
    apply ech_of_mid (s := 3 * s + 2 ^ (k + 1 + 1)) (by omega) h3' <;> rw [h2, h4] <;> omega

/-- (CA ii, interior of a zero-run) -/
theorem CA_b {x a W : ℕ} (ha : 1 ≤ a) (hz : zerosOn x a W) : zerosOn (3 * x) (a + 2) W := by
  by_cases hW : a ≤ W
  · obtain ⟨s, hs, hf⟩ := fits_of_zerosOn ha hW hz
    apply zerosOn_of_fits (by omega) (modEq_three_mul hs)
    obtain ⟨h1, h2⟩ := hf
    have h4 : (2 : ℤ) ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
    constructor <;> rw [h4] <;> linarith
  · intro i h1 h2; omega

/-- (CA ii, top of a zero-run) -/
theorem CA_c {x a w : ℕ} (ha : 1 ≤ a) (haw : a + 2 ≤ w) (hz : zerosOn x a w) (he : ech x w) :
    ech (3 * x) w := by
  obtain ⟨s, hs, hf⟩ := fits_of_zerosOn ha (by omega) hz
  have hpw : (2 : ℤ) ^ (a + 2) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) haw
  have h4 : (2 : ℤ) ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
  obtain ⟨h1, h2⟩ := hf
  rcases modEq_lift hs with h' | h'
  · exfalso
    exact not_ech_of_fits (by omega) h' ⟨by linarith, by linarith⟩ he
  · have h3 : ((3 * x : ℕ) : ℤ) ≡ 3 * s + 2 ^ w [ZMOD 2 ^ (w + 1)] := by
      refine (modEq_three_mul h').trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by rw [pow_succ]; ring⟩
    apply ech_of_mid (by omega) h3 <;> linarith


theorem digits_getD (x i : ℕ) : (Nat.digits 2 x).getD i 0 = bitN x i := by
  induction i generalizing x with
  | zero =>
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp [bitN]
    · rw [Nat.digits_def' (by norm_num) h]; simp [bitN]
  | succ i ih =>
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp [bitN]
    · rw [Nat.digits_def' (by norm_num) h]
      simp only [List.getD_cons_succ, ih, bitN]
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

theorem length_digits_two (x : ℕ) : (Nat.digits 2 x).length = Nat.size x := by
  apply le_antisymm
  · rw [Nat.digits_length_le_iff (by norm_num)]; exact Nat.lt_size_self x
  · rw [Nat.size_le]; rw [← Nat.digits_length_le_iff (by norm_num)]

theorem count_zip (d : List ℕ) :
    ((d.zip d.tail).filter (fun p => decide (p.1 ≠ p.2))).length =
      ((range (d.length - 1)).filter (fun i => d.getD i 0 ≠ d.getD (i + 1) 0)).card := by
  induction d with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      simp only [List.tail_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [List.zip_cons_cons, List.filter_cons, Finset.card_filter, Finset.sum_range_succ']
      rw [Finset.card_filter] at ih
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      split_ifs with h1 h2 h2 <;> simp_all

theorem changes_eq (x : ℕ) : changes x = ((range (Nat.size x + 1)).filter (ech x)).card := by
  unfold changes
  simp only
  rw [count_zip]
  have hlen : ([0] ++ Nat.digits 2 x ++ [0]).length - 1 = Nat.size x + 1 := by
    simp [length_digits_two]
  rw [hlen]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hg : ∀ j, ([0] ++ Nat.digits 2 x ++ [0]).getD (j + 1) 0 = bitN x j := by
    intro j
    rw [List.append_assoc, List.singleton_append, List.getD_cons_succ]
    by_cases hj : j < (Nat.digits 2 x).length
    · rw [List.getD_append _ _ _ _ hj, digits_getD]
    · push Not at hj
      rw [List.getD_append_right _ _ _ _ hj]
      have : x < 2 ^ j := by
        rw [← Nat.digits_length_le_iff (by norm_num)]; exact hj
      simp only [bitN, Nat.div_eq_of_lt this, Nat.zero_mod]
      rcases Nat.eq_zero_or_pos (j - (Nat.digits 2 x).length) with h | h
      · rw [h]; rfl
      · exact List.getD_eq_default _ _ (by simp; omega)
  rw [hg]
  cases i with
  | zero => simp [ech, bitN]; omega
  | succ i =>
    rw [hg]
    simp only [ech, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    exact ne_comm

end X2x3
