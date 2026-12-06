import X2x3.ABCStatement
import X2x3.Main

/-!
# abc ⇒ bounds on runs and digit changes of `3^n` — proofs (CLAIM ABC-1)

The abc conjecture is only ever a hypothesis `ABCBound f`; no axiom is introduced.

1. `longestRun` in terms of `bitN`; existence of a longest run.
2. A block of equal bits gives a 3-term relation (`run_triple`):
   `x = r + 2^k s` (block of zeros) or `x + r = 2^k s` (block of ones), with `2^ℓ · r · s ≤ 2x`.
3. `rad` facts and the abc step (`abc_three`): the gcd is `3^e`, after dividing `rad ≤ 6rs/9^e`.
4. `abc_A`, `abc_B`, `runs_C`, `abc_C`.
-/

namespace X2x3
open Finset

/-! ### 1. `HasRun` and `longestRun` via `bitN` -/

theorem hasRun_iff (x j ℓ : ℕ) :
    HasRun x j ℓ ↔ j + ℓ ≤ Nat.size x ∧ ∀ i < ℓ, bitN x (j + i) = bitN x j := by
  simp only [HasRun, digits_getD, length_digits_two]

theorem le_longestRun {x j ℓ : ℕ} (h : HasRun x j ℓ) : ℓ ≤ longestRun x := by
  have h1 := h.1
  unfold longestRun
  apply Finset.le_sup (f := id) (b := ℓ)
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, j, by omega, h⟩

theorem exists_longestRun (x : ℕ) : ∃ j, HasRun x j (longestRun x) := by
  have hne : ((Finset.range ((Nat.digits 2 x).length + 1)).filter
      (fun ℓ => ∃ j < (Nat.digits 2 x).length + 1, HasRun x j ℓ)).Nonempty :=
    ⟨0, by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, 0, by omega, by simp [HasRun]⟩⟩
  obtain ⟨ℓ, hℓ, heq⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [Finset.mem_filter] at hℓ
  obtain ⟨j, -, hj⟩ := hℓ.2
  refine ⟨j, ?_⟩
  unfold longestRun
  rw [heq]
  exact hj

theorem one_le_longestRun {x : ℕ} (hx : 0 < x) : 1 ≤ longestRun x := by
  apply le_longestRun (j := 0)
  rw [hasRun_iff]
  have : 1 ≤ Nat.size x := by
    rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Nat.size_eq_zero] at h0; omega
  exact ⟨by omega, fun i hi => by
    have : i = 0 := by omega
    subst this; rfl⟩

/-! ### 2. A block of equal bits gives a 3-term relation -/

theorem mod_of_const_bits (y b : ℕ) (hb : b ≤ 1) :
    ∀ ℓ : ℕ, (∀ i < ℓ, y / 2 ^ i % 2 = b) → y % 2 ^ ℓ = b * (2 ^ ℓ - 1) := by
  intro ℓ
  induction ℓ with
  | zero => intro _; simp [Nat.mod_one]
  | succ ℓ ih =>
    intro h
    rw [Nat.mod_pow_succ, ih (fun i hi => h i (by omega)), h ℓ (by omega), pow_succ]
    have hP : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    interval_cases b
    · simp
    · simp only [one_mul, mul_one]; omega

theorem size_facts {x : ℕ} (hx : 0 < x) : x < 2 ^ Nat.size x ∧ 2 ^ (Nat.size x - 1) ≤ x := by
  refine ⟨Nat.lt_size_self x, Nat.lt_size.mp ?_⟩
  have : 1 ≤ Nat.size x := by
    rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Nat.size_eq_zero] at h0; omega
  omega

/-- A block of `ℓ ≥ 1` equal bits of an odd `x` at positions `[j, j+ℓ)` gives
`x = r + 2^k s` or `x + r = 2^k s` (`k = j + ℓ`) with `r, s ≥ 1` and `2^ℓ · (r s) ≤ 2x`. -/
theorem run_triple {x j ℓ : ℕ} (hx : x % 2 = 1) (h : HasRun x j ℓ) (hℓ : 1 ≤ ℓ) :
    ∃ r s k : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ (x = r + 2 ^ k * s ∨ x + r = 2 ^ k * s) ∧
      2 ^ ℓ * (r * s) ≤ 2 * x := by
  rw [hasRun_iff] at h
  obtain ⟨hjl, hb⟩ := h
  have hx0 : 0 < x := by omega
  obtain ⟨hxlt, hxge⟩ := size_facts hx0
  have h2j : 2 ^ j ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hxge
  set y := x / 2 ^ j with hy
  set b := bitN x j with hbdef
  have hb1 : b ≤ 1 := by rw [hbdef, bitN]; omega
  have hyb : ∀ i < ℓ, y / 2 ^ i % 2 = b := by
    intro i hi
    rw [hy, Nat.div_div_eq_div_mul, ← pow_add]
    exact hb i hi
  have hym := mod_of_const_bits y b hb1 ℓ hyb
  set q := y / 2 ^ ℓ with hq
  set m := x % 2 ^ j with hm
  have hmlt : m < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hxdec : x = m + 2 ^ j * y := (Nat.mod_add_div x (2 ^ j)).symm
  have hydec : y = y % 2 ^ ℓ + 2 ^ ℓ * q := (Nat.mod_add_div y (2 ^ ℓ)).symm
  have hk : 2 ^ (j + ℓ) = 2 ^ j * 2 ^ ℓ := pow_add 2 j ℓ
  have hQ : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hmodd : j ≠ 0 → m % 2 = 1 := fun hj0 => by
    rw [hm, Nat.mod_mod_of_dvd x (dvd_pow_self 2 hj0)]; exact hx
  clear_value q m y
  interval_cases b
  · -- block of zeros: x = m + 2^k q
    rw [hym, zero_mul, zero_add] at hydec
    have hj0 : j ≠ 0 := by
      intro hj0
      have := hb 0 hℓ
      rw [hj0] at hbdef
      simp [bitN] at hbdef
      omega
    have hm1 : 1 ≤ m := by
      have := hmodd hj0
      omega
    have hxe : x = m + 2 ^ (j + ℓ) * q := by
      rw [hk, mul_assoc, ← hydec]; exact hxdec
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero, add_zero] at hxe
        omega
      · exact h0
    refine ⟨m, q, j + ℓ, hm1, hq1, Or.inl hxe, ?_⟩
    have : 2 ^ ℓ * (m * q) ≤ 2 ^ ℓ * (2 ^ j * q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmlt.le)
    have h2 : 2 ^ ℓ * (2 ^ j * q) = 2 ^ (j + ℓ) * q := by rw [hk]; ring
    omega
  · -- block of ones: x + (2^j - m) = 2^k (q + 1)
    rw [hym, one_mul] at hydec
    have hxe : x + (2 ^ j - m) = 2 ^ (j + ℓ) * (q + 1) := by
      have e1 : 2 ^ j * y + 2 ^ j = 2 ^ (j + ℓ) * (q + 1) := by
        rw [hydec, hk]
        have : 2 ^ ℓ - 1 + 2 ^ ℓ * q + 1 = 2 ^ ℓ * (q + 1) := by
          have := Nat.sub_add_cancel hQ
          rw [mul_add, mul_one]; omega
        calc 2 ^ j * (2 ^ ℓ - 1 + 2 ^ ℓ * q) + 2 ^ j
            = 2 ^ j * (2 ^ ℓ - 1 + 2 ^ ℓ * q + 1) := by ring
          _ = 2 ^ j * 2 ^ ℓ * (q + 1) := by rw [this]; ring
      omega
    refine ⟨2 ^ j - m, q + 1, j + ℓ, by omega, by omega, Or.inr hxe, ?_⟩
    have : 2 ^ ℓ * ((2 ^ j - m) * (q + 1)) ≤ 2 ^ ℓ * (2 ^ j * (q + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2 ^ ℓ * (2 ^ j * (q + 1)) = 2 ^ (j + ℓ) * (q + 1) := by rw [hk]; ring
    omega

/-! ### 3. `rad` and the abc step -/

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem rad_le {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem rad_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : rad (a * b) ≤ rad a * rad b := by
  classical
  unfold rad
  rw [Nat.primeFactors_mul ha hb]
  have h := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun p => p)
  have hpos : 0 < ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hpos
    _ = _ := h

theorem rad_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) : rad (p ^ k) ≤ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [rad]; exact hp.one_lt.le
  · rw [rad, Nat.primeFactors_prime_pow hk.ne' hp]; simp

theorem rad_bound {u v k i : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    rad (u * 2 ^ k * v * 3 ^ i) ≤ 6 * (u * v) := by
  have h2 : 2 ^ k ≠ 0 := by positivity
  have h3 : 3 ^ i ≠ 0 := by positivity
  have a1 := rad_mul_le (a := u * 2 ^ k * v) (b := 3 ^ i) (by positivity) h3
  have a2 := rad_mul_le (a := u * 2 ^ k) (b := v) (by positivity) hv
  have a3 := rad_mul_le (a := u) (b := 2 ^ k) hu h2
  have b1 := rad_prime_pow_le Nat.prime_three i
  have b2 := rad_prime_pow_le Nat.prime_two k
  have b3 := rad_le hu
  have b4 := rad_le hv
  calc rad (u * 2 ^ k * v * 3 ^ i) ≤ rad u * rad (2 ^ k) * rad v * rad (3 ^ i) := by
        refine a1.trans (Nat.mul_le_mul_right _ (a2.trans (Nat.mul_le_mul_right _ a3)))
    _ ≤ u * 2 * v * 3 := by gcongr
    _ = 6 * (u * v) := by ring

/-- The abc step. From `3^n = r + 2^k s` or `3^n + r = 2^k s` (`r, s ≥ 1`): the gcd of the triple is
some `3^e`, after dividing by it the radical is `≤ 6rs/9^e` and the largest term is `≥ 3^n/3^e`. -/
theorem abc_three {f : ℝ → ℝ} (hf : ABCBound f) {n r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h : 3 ^ n = r + 2 ^ k * s ∨ 3 ^ n + r = 2 ^ k * s) :
    ∃ e ≤ n, ∃ R : ℕ, 1 ≤ R ∧ (R : ℝ) ≤ 6 * (r * s) / 9 ^ e ∧ (3 : ℝ) ^ n / 3 ^ e ≤ f R := by
  -- the gcd of (r, 2^k s) or (3^n, r)
  set a := if 3 ^ n = r + 2 ^ k * s then r else 3 ^ n with ha
  set b := if 3 ^ n = r + 2 ^ k * s then 2 ^ k * s else r with hb
  set g := Nat.gcd a b with hg
  have hgr : g ∣ r := by
    by_cases hc : 3 ^ n = r + 2 ^ k * s
    · rw [hg, ha, ite_eq_left hc]; exact Nat.gcd_dvd_left _ _
    · rw [hg, hb, ite_eq_right hc]; exact Nat.gcd_dvd_right _ _
  have hg3 : g ∣ 3 ^ n := by
    by_cases hc : 3 ^ n = r + 2 ^ k * s
    · rw [hg, ha, hb, ite_eq_left hc, ite_eq_left hc, hc]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · rw [hg, ha, ite_eq_right hc]; exact Nat.gcd_dvd_left _ _
  have hg2s : g ∣ 2 ^ k * s := by
    by_cases hc : 3 ^ n = r + 2 ^ k * s
    · rw [hg, hb, ite_eq_left hc]; exact Nat.gcd_dvd_right _ _
    · have h' : 3 ^ n + r = 2 ^ k * s := h.resolve_left hc
      rw [← h']; exact Nat.dvd_add hg3 hgr
  obtain ⟨e, he, hge⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hg3
  have hcop : Nat.Coprime g (2 ^ k) := by
    rw [hge]; exact Nat.Coprime.pow e k (by norm_num)
  have hgs : g ∣ s := hcop.dvd_of_dvd_mul_left hg2s
  obtain ⟨r', hr'⟩ := hgr
  obtain ⟨s', hs'⟩ := hgs
  have hgpos : 0 < g := by rw [hge]; positivity
  have hr'0 : r' ≠ 0 := by rintro rfl; rw [mul_zero] at hr'; omega
  have hs'0 : s' ≠ 0 := by rintro rfl; rw [mul_zero] at hs'; omega
  have h3n : 3 ^ n = g * 3 ^ (n - e) := by rw [hge, ← pow_add]; congr 1; omega
  -- coprimality of a/g, b/g
  have hcopab : Nat.Coprime (a / g) (b / g) :=
    Nat.coprime_div_gcd_div_gcd (by rw [← hg]; exact hgpos)
  -- the radical bound
  set R := rad (r' * 2 ^ k * s' * 3 ^ (n - e)) with hR
  have hR1 : 1 ≤ R := rad_pos _
  have hRle : R ≤ 6 * (r' * s') := rad_bound hr'0 hs'0
  have hRreal : (R : ℝ) ≤ 6 * (r * s) / 9 ^ e := by
    have h9 : (9 : ℝ) ^ e = (3 : ℝ) ^ e * 3 ^ e := by rw [← mul_pow]; norm_num
    rw [le_div_iff₀ (by positivity), hr', hs', hge]
    push_cast
    have : (R : ℝ) ≤ 6 * (r' * s') := by exact_mod_cast hRle
    rw [h9]
    nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) e]
  refine ⟨e, he, R, hR1, hRreal, ?_⟩
  have hdiv : (3 : ℝ) ^ n / 3 ^ e = ((3 ^ (n - e) : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ^ n = ((3 ^ n : ℕ) : ℝ) := by push_cast; rfl
    rw [h3, h3n, hge]; push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
  rw [hdiv]
  by_cases hc : 3 ^ n = r + 2 ^ k * s
  · -- triple (r', 2^k s', 3^(n-e))
    have hag : a / g = r' := by
      rw [ha, ite_eq_left hc, hr']; exact Nat.mul_div_cancel_left _ hgpos
    have hbg : b / g = 2 ^ k * s' := by
      rw [hb, ite_eq_left hc, hs', mul_left_comm]; exact Nat.mul_div_cancel_left _ hgpos
    rw [hag, hbg] at hcopab
    have hsum : r' + 2 ^ k * s' = 3 ^ (n - e) := by
      apply Nat.eq_of_mul_eq_mul_left hgpos
      rw [← h3n, hc, hr', hs']; ring
    have := hf r' (2 ^ k * s') (3 ^ (n - e)) (Nat.pos_of_ne_zero hr'0) (by positivity) hsum hcopab
    rw [hR]
    convert this using 3
    ring_nf
  · -- triple (3^(n-e), r', 2^k s')
    have h' : 3 ^ n + r = 2 ^ k * s := h.resolve_left hc
    have hag : a / g = 3 ^ (n - e) := by
      rw [ha, ite_eq_right hc, h3n]; exact Nat.mul_div_cancel_left _ hgpos
    have hbg : b / g = r' := by
      rw [hb, ite_eq_right hc, hr']; exact Nat.mul_div_cancel_left _ hgpos
    rw [hag, hbg] at hcopab
    have hsum : 3 ^ (n - e) + r' = 2 ^ k * s' := by
      apply Nat.eq_of_mul_eq_mul_left hgpos
      rw [mul_add, ← h3n, ← hr', h', hs']; ring
    have := hf (3 ^ (n - e)) r' (2 ^ k * s') (by positivity) (Nat.pos_of_ne_zero hr'0) hsum hcopab
    have hle : ((3 ^ (n - e) : ℕ) : ℝ) ≤ ((2 ^ k * s' : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ^ (n - e) ≤ 2 ^ k * s' by omega)
    refine hle.trans ?_
    rw [hR]
    convert this using 3
    ring_nf

/-! ### 4. The main statements -/

theorem abc_A : ABC_A := by
  intro f hf hmono n
  set x := 3 ^ n with hx
  have hodd : x % 2 = 1 := odd3 n
  obtain ⟨j, hj⟩ := exists_longestRun x
  have hℓ := one_le_longestRun (x := x) (by positivity)
  obtain ⟨r, s, k, hr, hs, hrel, hbound⟩ := run_triple hodd hj hℓ
  obtain ⟨e, he, R, hR1, hRle, hmain⟩ := abc_three hf hr hs hrel
  have hb : ((2 ^ longestRun x * (r * s) : ℕ) : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by exact_mod_cast hbound
  rw [hx] at hb; push_cast at hb
  have hstep : 6 * ((r : ℝ) * s) / 9 ^ e ≤ 12 * 3 ^ n / (2 ^ longestRun (3 ^ n) * 9 ^ e) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 : (0 : ℝ) < 9 ^ e := by positivity
    nlinarith
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  refine ⟨e, he, hmain.trans (hmono (by simpa using hR1') ?_ (hRle.trans hstep))⟩
  simp only [Set.mem_Ici]
  linarith

theorem abc_B : ABC_B := by
  intro K η hK hη hf n
  have hmono : MonotoneOn (fun R : ℝ => K * R ^ (1 + η)) (Set.Ici 1) := by
    intro a ha b hb hab
    have ha' : (1 : ℝ) ≤ a := ha
    have : a ^ (1 + η) ≤ b ^ (1 + η) := Real.rpow_le_rpow (by linarith) hab (by linarith)
    exact mul_le_mul_of_nonneg_left this hK.le
  obtain ⟨e, he, h⟩ := abc_A _ hf hmono n
  set ℓ := longestRun (3 ^ n)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hRpos : (0 : ℝ) < 12 * 3 ^ n / (2 ^ ℓ * 9 ^ e) := by positivity
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hK.ne' (by positivity),
    Real.log_rpow hRpos, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    show Real.log 9 = 2 * Real.log 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num] at hlog
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hkey : (ℓ : ℝ) * ((1 + η) * Real.log 2) ≤
      η * n * Real.log 3 + (1 + η) * Real.log 12 + Real.log K := by
    nlinarith [mul_nonneg hη (mul_nonneg he0 h3.le), mul_nonneg he0 h3.le]
  have hpos : 0 < (1 + η) * Real.log 2 := by positivity
  calc (ℓ : ℝ) = ℓ * ((1 + η) * Real.log 2) / ((1 + η) * Real.log 2) := by field_simp
    _ ≤ (η * n * Real.log 3 + (1 + η) * Real.log 12 + Real.log K) / ((1 + η) * Real.log 2) :=
        div_le_div_of_nonneg_right hkey hpos.le
    _ = _ := by unfold Real.logb; field_simp

theorem bits_const {x j' j : ℕ} (h : ∀ i, j' < i → i < j → ¬ ech x i) :
    ∀ i, j' ≤ i → i < j → bitN x i = bitN x j' := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; rfl
  | succ i hi ih =>
    intro hij
    have := h (i + 1) (by omega) hij
    simp only [ech, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ne_eq, not_not] at this
    rw [this, ih (by omega)]

theorem runs_aux {x : ℕ} (hx : x % 2 = 1) :
    ∀ j, j ≤ Nat.size x → ech x j → j ≤ longestRun x * ((Finset.Icc 1 j).filter (ech x)).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hjL hje
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have h0 : ech x 0 := ech_zero_of_odd hx
  set j' := Nat.findGreatest (ech x) (j - 1) with hj'
  have hj'e : ech x j' := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) h0
  have hj'le : j' ≤ j - 1 := Nat.findGreatest_le _
  have hgreat : ∀ i, j' < i → i < j → ¬ ech x i := fun i h1 h2 =>
    Nat.findGreatest_is_greatest h1 (by omega)
  have hrun : HasRun x j' (j - j') := by
    rw [hasRun_iff]
    refine ⟨by omega, fun i hi => bits_const hgreat (j' + i) (by omega) (by omega)⟩
  have hlen := le_longestRun hrun
  have hih := ih j' (by omega) (by omega) hj'e
  have hsub : insert j ((Finset.Icc 1 j').filter (ech x)) ⊆ (Finset.Icc 1 j).filter (ech x) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi with rfl | ⟨⟨a, b⟩, c⟩
    · exact ⟨⟨by omega, le_rfl⟩, hje⟩
    · exact ⟨⟨a, by omega⟩, c⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp; omega)] at hcard
  calc j = (j - j') + j' := by omega
    _ ≤ longestRun x + longestRun x * ((Finset.Icc 1 j').filter (ech x)).card := by omega
    _ = longestRun x * (((Finset.Icc 1 j').filter (ech x)).card + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

theorem runs_C : Runs_C := by
  intro x hx
  rw [length_digits_two]
  have hx0 : 0 < x := by omega
  have h1 := runs_aux hx (Nat.size x) le_rfl (ech_size hx0)
  have hsub : insert 0 ((Finset.Icc 1 (Nat.size x)).filter (ech x)) ⊆
      (Finset.range (Nat.size x + 1)).filter (ech x) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    rcases hi with rfl | ⟨⟨a, b⟩, c⟩
    · exact ⟨by omega, ech_zero_of_odd hx⟩
    · exact ⟨by omega, c⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp), ← changes_eq] at hcard
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

/-- Runs ⇒ changes for `3^n`, in real form: `L_n ≤ ℓ_n · (changes(3^n) - 1)`, with `θ n < L_n`. -/
theorem theta_lt_run_mul (n : ℕ) :
    (n : ℝ) * Real.logb 2 3 < longestRun (3 ^ n) * ((changes (3 ^ n) : ℝ) - 1) := by
  have hR := runs_C (3 ^ n) (odd3 n)
  rw [length_digits_two] at hR
  have hc := changes_ge_two n
  have hL := L_lower n
  have hθ : θ = Real.logb 2 3 := rfl
  have hR' : ((Nat.size (3 ^ n) : ℕ) : ℝ) ≤ ((longestRun (3 ^ n) * (changes (3 ^ n) - 1) : ℕ) : ℝ) := by
    exact_mod_cast hR
  rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hR'
  unfold L at hL
  push_cast at hR'
  rw [← hθ]
  linarith

theorem abc_C : ABC_C := by
  intro K η hK hη hf β
  have hB := abc_B K η hK hη hf
  have hβ1 : ∀ n, 1 ≤ β n := fun n =>
    (show (1 : ℝ) ≤ longestRun (3 ^ n) by exact_mod_cast one_le_longestRun (by positivity)).trans (hB n)
  have key : ∀ n : ℕ, (n : ℝ) * Real.logb 2 3 < β n * ((changes (3 ^ n) : ℝ) - 1) := by
    intro n
    have h1 := theta_lt_run_mul n
    have hc : (1 : ℝ) ≤ (changes (3 ^ n) : ℝ) - 1 := by
      have := changes_ge_two n
      have : (2 : ℝ) ≤ changes (3 ^ n) := by exact_mod_cast this
      linarith
    have h2 : (longestRun (3 ^ n) : ℝ) ≤ β n := hB n
    nlinarith
  refine ⟨key, fun m => ?_⟩
  unfold F
  push_cast
  apply Finset.sum_le_sum
  intro n _
  have hb := hβ1 n
  have := key n
  have : (n : ℝ) * Real.logb 2 3 / β n < (changes (3 ^ n) : ℝ) - 1 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

end X2x3
