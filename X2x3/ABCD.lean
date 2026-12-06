import X2x3.ABC

/-!
# (D) Robert–Stewart–Tenenbaum-form abc ⇒ `ℓ_n ≪ √(n / log n)` and `F(m) ≫ m^{3/2} √(log m)`

The abc conjecture is only a hypothesis `ABCBound (rstF κ C₀)`; no axiom is introduced.
-/

namespace X2x3
open Finset

/-- `log t / log log t` is increasing on `[16, ∞)` (it is on `[e^e, ∞)`). -/
theorem phi_mono {a b : ℝ} (ha : 16 ≤ a) (hab : a ≤ b) :
    Real.log a / Real.log (Real.log a) ≤ Real.log b / Real.log (Real.log b) := by
  have h16 : Real.exp 1 ≤ Real.log 16 := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hu : Real.exp 1 ≤ Real.log a := h16.trans (Real.log_le_log (by norm_num) ha)
  have huv : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hv : Real.exp 1 ≤ Real.log b := hu.trans huv
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlu : 0 < Real.log (Real.log a) := Real.log_pos (by linarith)
  have hlv : 0 < Real.log (Real.log b) := Real.log_pos (by linarith)
  have hanti := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr hv) huv
  simp only at hanti
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at hanti
  rw [div_le_div_iff₀ hlu hlv]
  linarith

theorem rst_exp_mono {κ R T : ℝ} (hκ : 0 ≤ κ) (hRT : R ≤ T) :
    Real.exp (κ * Real.sqrt (Real.log (max R 16) / Real.log (Real.log (max R 16)))) ≤
      Real.exp (κ * Real.sqrt (Real.log (max T 16) / Real.log (Real.log (max T 16)))) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  exact phi_mono (le_max_right _ _) (max_le_max hRT le_rfl)

theorem log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

theorem log_three_lt : Real.log 3 < 1.3863 := by
  have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

theorem log_twelve_lt : Real.log 12 < 2.7726 := by
  have : Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
  have h4 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

/-- `log T / log log T ≤ 4 n / log n` for `T = 12 · 3^n`, `n ≥ 3`. -/
theorem phi_T_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log (12 * 3 ^ n) / Real.log (Real.log (12 * 3 ^ n)) ≤ 4 * (n / Real.log n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogT : Real.log (12 * 3 ^ n) = Real.log 12 + n * Real.log 3 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h3 := log_three_gt_one
  have h3' := log_three_lt
  have h12 := log_twelve_lt
  have h12p : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hge : (n : ℝ) ≤ Real.log (12 * 3 ^ n) := by rw [hlogT]; nlinarith
  have hle : Real.log (12 * 3 ^ n) ≤ 4 * n := by rw [hlogT]; nlinarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hll : Real.log n ≤ Real.log (Real.log (12 * 3 ^ n)) := Real.log_le_log (by linarith) hge
  have hllpos : 0 < Real.log (Real.log (12 * 3 ^ n)) := lt_of_lt_of_le hlogn hll
  rw [div_le_iff₀ hllpos]
  calc Real.log (12 * 3 ^ n) ≤ 4 * n := hle
    _ = 4 * (n / Real.log n) * Real.log n := by field_simp
    _ ≤ 4 * (n / Real.log n) * Real.log (Real.log (12 * 3 ^ n)) :=
        mul_le_mul_of_nonneg_left hll (by positivity)

theorem one_le_sqrt_n_div_log {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.sqrt (n / Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith)
  rw [Real.one_le_sqrt, le_div_iff₀ hlogn]
  linarith

theorem abc_D_run : ABC_D_run := by
  intro κ C₀ hκ hf
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (12 * C₀ ^ 2) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨max n₁ 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  have hn1 : n₁ ≤ n := le_of_max_le_left hn
  set x := 3 ^ n with hx
  obtain ⟨j, hj⟩ := exists_longestRun x
  have hℓ := one_le_longestRun (x := x) (by positivity)
  obtain ⟨r, s, k, hr, hs, hrel, hbound⟩ := run_triple (odd3 n) hj hℓ
  obtain ⟨e, -, R, hR1, hRle, hmain⟩ := abc_three hf hr hs hrel
  set ℓ := longestRun x with hℓdef
  set X : ℝ := (3 : ℝ) ^ n with hX
  set G : ℝ := (3 : ℝ) ^ e with hG
  have hXpos : 0 < X := by positivity
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have h9 : (9 : ℝ) ^ e = G * G := by rw [hG, ← mul_pow]; norm_num
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hb : (2 : ℝ) ^ ℓ * (r * s) ≤ 2 * X := by
    have : ((2 ^ ℓ * (r * s) : ℕ) : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by exact_mod_cast hbound
    rw [hx] at this; push_cast at this; rw [hX]; exact this
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hrs0 : (0 : ℝ) ≤ r * s := by positivity
  -- R · 9^e ≤ 6 r s, hence R · G² · 2^ℓ ≤ 12 X
  have hR9 : (R : ℝ) * (G * G) ≤ 6 * (r * s) := by
    rw [← h9]; rwa [le_div_iff₀ (by positivity)] at hRle
  have hRG : (R : ℝ) * (G * G) * 2 ^ ℓ ≤ 12 * X := by
    have := mul_le_mul_of_nonneg_right hR9 (show (0 : ℝ) ≤ 2 ^ ℓ by positivity)
    nlinarith
  have hGG1 : 1 ≤ G * G := one_le_mul_of_one_le_of_one_le hG1 hG1
  have hGG : G * G ≤ 12 * X := by
    have : G * G ≤ (R : ℝ) * (G * G) * 2 ^ ℓ := by
      calc G * G = 1 * (G * G) * 1 := by ring
        _ ≤ (R : ℝ) * (G * G) * 2 ^ ℓ := by gcongr
    linarith
  have hRT : (R : ℝ) ≤ 12 * X := by
    have : (R : ℝ) ≤ (R : ℝ) * (G * G) * 2 ^ ℓ := by
      calc (R : ℝ) = R * 1 * 1 := by ring
        _ ≤ (R : ℝ) * (G * G) * 2 ^ ℓ := by gcongr
    linarith
  rcases le_max_iff.mp hmain with hC | hM
  · -- the constant branch is impossible for n ≥ n₁
    exfalso
    have hXC : X ≤ C₀ * G := by rwa [div_le_iff₀ (by positivity)] at hC
    have hC0 : 0 < C₀ * G := lt_of_lt_of_le hXpos hXC
    have hsq : X * X ≤ C₀ ^ 2 * (G * G) := by
      have := mul_self_le_mul_self hXpos.le hXC
      linarith [show C₀ * G * (C₀ * G) = C₀ ^ 2 * (G * G) by ring]
    have hsq2 : X * X ≤ (12 * C₀ ^ 2) * X := by
      have := mul_le_mul_of_nonneg_left hGG (sq_nonneg C₀)
      linarith
    have hX12 : X ≤ 12 * C₀ ^ 2 := le_of_mul_le_mul_right (by linarith) hXpos
    have : (3 : ℝ) ^ n₁ ≤ X := pow_le_pow_right₀ (by norm_num) hn1
    linarith
  · set E := Real.exp (κ * Real.sqrt (Real.log (max (12 * X) 16) /
      Real.log (Real.log (max (12 * X) 16)))) with hE
    have hEpos : 0 < E := Real.exp_pos _
    have hM' : X / G ≤ R * E :=
      hM.trans (mul_le_mul_of_nonneg_left (rst_exp_mono hκ hRT) (by positivity))
    rw [div_le_iff₀ (by positivity)] at hM'
    -- X · G · 2^ℓ ≤ R G² 2^ℓ E ≤ 12 X E, so 2^ℓ ≤ 12 E
    have h1 : X * G * 2 ^ ℓ ≤ 12 * X * E := by
      have a := mul_le_mul_of_nonneg_right hM' (show (0 : ℝ) ≤ G * 2 ^ ℓ by positivity)
      have b := mul_le_mul_of_nonneg_right hRG hEpos.le
      calc X * G * 2 ^ ℓ = X * (G * 2 ^ ℓ) := by ring
        _ ≤ R * E * G * (G * 2 ^ ℓ) := a
        _ = (R : ℝ) * (G * G) * 2 ^ ℓ * E := by ring
        _ ≤ 12 * X * E := b
    have h2 : (2 : ℝ) ^ ℓ ≤ 12 * E := by
      have c : X * 2 ^ ℓ ≤ X * G * 2 ^ ℓ := by
        have := mul_le_mul_of_nonneg_left hG1 (show (0 : ℝ) ≤ X * 2 ^ ℓ by positivity)
        linarith [show X * 2 ^ ℓ * G = X * G * 2 ^ ℓ by ring]
      have : X * 2 ^ ℓ ≤ X * (12 * E) := by linarith
      exact le_of_mul_le_mul_left this hXpos
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) hEpos.ne', hE, Real.log_exp] at hlog
    have hT16 : max (12 * X) 16 = 12 * 3 ^ n := by
      have : (3 : ℝ) ^ 3 ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn3
      rw [max_eq_left (by rw [hX]; nlinarith)]
    rw [hT16] at hlog
    have hphi := phi_T_le hn3
    set y : ℝ := (n : ℝ) / Real.log n with hy
    have hy1 := one_le_sqrt_n_div_log (show 2 ≤ n by omega)
    have hsq : Real.sqrt (Real.log (12 * 3 ^ n) / Real.log (Real.log (12 * 3 ^ n))) ≤
        2 * Real.sqrt y := by
      calc _ ≤ Real.sqrt (4 * y) := Real.sqrt_le_sqrt hphi
        _ = 2 * Real.sqrt y := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h12p : 0 < Real.log 12 := Real.log_pos (by norm_num)
    have hfin : (ℓ : ℝ) * Real.log 2 ≤ (Real.log 12 + 2 * κ) * Real.sqrt y := by
      have a := mul_le_mul_of_nonneg_left hsq hκ
      have b := mul_le_mul_of_nonneg_left hy1 h12p.le
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    linarith

/-- Per-row consequence: `log₂3 · √(n log n) < C · (changes(3^n) - 1)` whenever `ℓ_n ≤ C √(n / log n)`, `n ≥ 2`. -/
theorem changes_of_run_bound {n : ℕ} {C : ℝ} (hn : 2 ≤ n)
    (h : (longestRun (3 ^ n) : ℝ) ≤ C * Real.sqrt (n / Real.log n)) :
    Real.logb 2 3 * Real.sqrt (n * Real.log n) < C * ((changes (3 ^ n) : ℝ) - 1) := by
  have h1 := theta_lt_run_mul n
  have hc : (1 : ℝ) ≤ (changes (3 ^ n) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ changes (3 ^ n) := by exact_mod_cast changes_ge_two n
    linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  set y := Real.sqrt (n / Real.log n) with hy
  have hypos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hprod : y * Real.sqrt (n * Real.log n) = n := by
    rw [hy, ← Real.sqrt_mul (by positivity)]
    rw [show (n : ℝ) / Real.log n * (n * Real.log n) = n * n by field_simp]
    exact Real.sqrt_mul_self (by positivity)
  have h2 : (n : ℝ) * Real.logb 2 3 < C * y * ((changes (3 ^ n) : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (changes (3 ^ n) : ℝ) - 1 by linarith)
    linarith
  have h3 : y * (Real.logb 2 3 * Real.sqrt (n * Real.log n)) < y * (C * ((changes (3 ^ n) : ℝ) - 1)) := by
    calc y * (Real.logb 2 3 * Real.sqrt (n * Real.log n))
        = (y * Real.sqrt (n * Real.log n)) * Real.logb 2 3 := by ring
      _ = n * Real.logb 2 3 := by rw [hprod]
      _ < C * y * ((changes (3 ^ n) : ℝ) - 1) := h2
      _ = y * (C * ((changes (3 ^ n) : ℝ) - 1)) := by ring
  exact lt_of_mul_lt_mul_left h3 hypos.le

theorem abc_D_F : ABC_D_F := by
  intro κ C₀ hκ hf
  obtain ⟨n₀, hn₀⟩ := abc_D_run κ C₀ hκ hf
  set C := (Real.log 12 + 2 * κ) / Real.log 2 with hC
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h12p : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hCpos : 0 < C := by rw [hC]; positivity
  have hθ : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  refine ⟨Real.logb 2 3 / (6 * C), by positivity, 2 * n₀ + 16, fun m hm => ?_⟩
  set h := m / 2 with hh
  have hh2 : 2 ≤ h := by omega
  have hhn : n₀ ≤ h := by omega
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by omega)
  -- each row n ∈ [h, m) has changes ≥ (θ/C) √(h log h)
  set B := Real.logb 2 3 / C * Real.sqrt (h * Real.log h) with hB
  have hrow : ∀ n ∈ Finset.Ico h m, B ≤ (changes (3 ^ n) : ℝ) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have key := changes_of_run_bound (by omega) (hn₀ n (by omega))
    have hmono : Real.sqrt (h * Real.log h) ≤ Real.sqrt (n * Real.log n) := by
      apply Real.sqrt_le_sqrt
      have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh2
      have hhn' : (h : ℝ) ≤ n := by exact_mod_cast hn.1
      have := Real.log_le_log (by linarith) hhn'
      have := Real.log_pos (show (1 : ℝ) < h by linarith)
      nlinarith
    rw [hB, div_mul_eq_mul_div, div_le_iff₀ hCpos]
    have := mul_le_mul_of_nonneg_left hmono hθ.le
    linarith
  have hsum : ((Finset.Ico h m).card : ℝ) * B ≤ (F m : ℝ) := by
    have a := Finset.card_nsmul_le_sum (Finset.Ico h m) (fun n => (changes (3 ^ n) : ℝ)) B hrow
    have b : ∑ n ∈ Finset.Ico h m, (changes (3 ^ n) : ℝ) ≤ ∑ n ∈ Finset.range m, (changes (3 ^ n) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; exact hn.2)
        (fun _ _ _ => by positivity)
    rw [nsmul_eq_mul] at a
    unfold F; push_cast
    linarith
  rw [Nat.card_Ico] at hsum
  -- lower bounds in terms of m
  have hcard : (m : ℝ) / 2 ≤ ((m - h : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * h : ℝ) ≤ m := by exact_mod_cast (show 2 * h ≤ m by omega)
    linarith
  have hhm : (m : ℝ) / 4 ≤ h := by
    have : (m : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (show m ≤ 2 * h + 1 by omega)
    linarith
  have hlogh : Real.log m / 2 ≤ Real.log h := by
    have a : Real.log ((m : ℝ) / 4) ≤ Real.log h := Real.log_le_log (by positivity) hhm
    rw [Real.log_div (by positivity) (by norm_num)] at a
    have b : Real.log 16 ≤ Real.log m := Real.log_le_log (by norm_num) hm'
    have c : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt (m * Real.log m) / 3 ≤ Real.sqrt (h * Real.log h) := by
    have : Real.sqrt (m * Real.log m) / 3 = Real.sqrt (m * Real.log m / 9) := by
      rw [Real.sqrt_div' _ (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [this]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul hhm hlogh (by positivity) (by positivity)
    nlinarith
  have hrpow : (m : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log m) = m * Real.sqrt (m * Real.log m) := by
    rw [Real.sqrt_mul (by positivity), show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [mul_assoc, hrpow]
  have hB' : Real.logb 2 3 / C * (Real.sqrt (m * Real.log m) / 3) ≤ B := by
    rw [hB]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hBnn : 0 ≤ Real.logb 2 3 / C * (Real.sqrt (m * Real.log m) / 3) := by positivity
  calc Real.logb 2 3 / (6 * C) * (m * Real.sqrt (m * Real.log m))
      = (m / 2) * (Real.logb 2 3 / C * (Real.sqrt (m * Real.log m) / 3)) := by field_simp; ring
    _ ≤ ((m - h : ℕ) : ℝ) * B := mul_le_mul hcard hB' hBnn (by positivity)
    _ ≤ F m := hsum

end X2x3
