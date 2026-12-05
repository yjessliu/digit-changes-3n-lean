import X2x3.Layer
import X2x3.Algebra

/-!
# Main theorem: `m^{3/2}/35 ≤ F m`
-/

namespace X2x3
open Finset

theorem changes_ge_two (n : ℕ) : 2 ≤ changes (3 ^ n) := by
  rw [changes_eq]
  have hpos : 0 < 3 ^ n := by positivity
  have hS : 1 ≤ Nat.size (3 ^ n) := by
    rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Nat.size_eq_zero] at h0; omega
  have hsub : ({0, Nat.size (3 ^ n)} : Finset ℕ) ⊆ (range (Nat.size (3 ^ n) + 1)).filter (ech (3 ^ n)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hi with rfl | rfl
    · exact ⟨by omega, ech_zero_of_odd (odd3 n)⟩
    · exact ⟨by omega, ech_size hpos⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega)] at this
  exact this

theorem F_ge_two_mul (m : ℕ) : 2 * m ≤ F m := by
  unfold F
  calc 2 * m = ∑ n ∈ range m, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun n _ => changes_ge_two n)

/-- the main estimate from the recursion, with σ = θ, J = 34, K = m + 4. -/
theorem main_ineq (m : ℕ) (hm : 30 ≤ m) :
    ((θ * 34 - 10 * θ - 4) * (Aarea m : ℝ)) ^ 2 * (2 * 34 - 13) ≤
      ((θ * (34 - 1) + 2) * (2 * θ * 34 - 10 * θ - 3) * (F m : ℝ)) ^ 2 * (2 * ((m : ℝ) + 4) - 13) := by
  have hθ := θ_bounds
  have h := recursion (pairs m) (fun p => len p.1 p.2) (fun p => life p.1 p.2) (F m : ℝ) (Aarea m : ℝ) θ
    (m + 4) 34 (by linarith) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast cover_card m)
    (fun p hp => by
      unfold pairs at hp
      simp only [Finset.mem_filter] at hp
      exact HB2 hp.2)
    (fun p hp => life_le hp)
    (fun J' hJ' => layer m J' (by omega))
    (by exact_mod_cast card_pairs_le m) (by norm_num) (by omega)
  push_cast at h
  exact h

theorem Aarea_ge (m : ℕ) : θ * (m : ℝ) ^ 2 / 2 ≤ Aarea m := by
  induction m with
  | zero => simp [Aarea]
  | succ m ih =>
    unfold Aarea at ih ⊢
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have h1 := L_lower m
    have hθ := θ_bounds
    have e : θ * ((m : ℝ) + 1) ^ 2 / 2 = θ * (m : ℝ) ^ 2 / 2 + θ * m + θ / 2 := by ring
    rw [e]
    linarith [hθ.2]

theorem rpow32_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem rpow32_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 2) : x ^ ((3 : ℝ) / 2) ≤ y := by
  have h0 : 0 ≤ x ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hx _
  rw [← rpow32_sq hx] at h
  exact (pow_le_pow_iff_left₀ h0 hy (by norm_num)).mp h

theorem small_case (m : ℕ) (hm : m ≤ 4900) : (m : ℝ) ^ ((3 : ℝ) / 2) / 35 ≤ (F m : ℝ) := by
  have h2 := F_ge_two_mul m
  have h2R : 2 * (m : ℝ) ≤ F m := by exact_mod_cast h2
  have hmR : (m : ℝ) ≤ 4900 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have : (m : ℝ) ^ ((3 : ℝ) / 2) ≤ 35 * F m := by
    apply rpow32_le hm0 (by linarith)
    have : (m : ℝ) ^ 3 ≤ (70 * m) ^ 2 := by nlinarith
    nlinarith
  linarith

theorem large_case (m : ℕ) (hm : 30 ≤ m) : (m : ℝ) ^ ((3 : ℝ) / 2) / 35 ≤ (F m : ℝ) := by
  have h := main_ineq m hm
  have hA := Aarea_ge m
  have hθ := θ_bounds
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hF0 : (0 : ℝ) ≤ F m := Nat.cast_nonneg _
  set A := (Aarea m : ℝ)
  set Fm := (F m : ℝ)
  set Y := θ * 34 - 10 * θ - 4 with hY
  set X := (θ * (34 - 1) + 2) * (2 * θ * 34 - 10 * θ - 3) with hX
  have hY0 : 0 ≤ Y := by rw [hY]; linarith
  have hYθ : 53.88 ≤ Y * θ := by rw [hY]; nlinarith
  have hX0 : 0 < X := by rw [hX]; nlinarith
  have hX1 : X ≤ 4830 := by
    rw [hX]
    have a1 : θ * (34 - 1) + 2 ≤ 54.31 := by linarith
    have a2 : 2 * θ * 34 - 10 * θ - 3 ≤ 88.93 := by linarith
    have a3 : 0 ≤ θ * (34 - 1) + 2 := by linarith
    have a4 : 0 ≤ 2 * θ * 34 - 10 * θ - 3 := by linarith
    nlinarith
  -- (Y θ m²/2)² · 55 ≤ (X F)² (2m - 5)
  have hYA : Y * (θ * (m : ℝ) ^ 2 / 2) ≤ Y * A := mul_le_mul_of_nonneg_left hA hY0
  have hYA0 : 0 ≤ Y * (θ * (m : ℝ) ^ 2 / 2) := by
    apply mul_nonneg hY0; have := hθ.1; positivity
  have hsq : (Y * (θ * (m : ℝ) ^ 2 / 2)) ^ 2 ≤ (Y * A) ^ 2 := pow_le_pow_left₀ hYA0 hYA 2
  have key : (Y * θ) ^ 2 * (m : ℝ) ^ 4 * 55 ≤ 4 * (X * Fm) ^ 2 * (2 * m) := by
    have e : (Y * (θ * (m : ℝ) ^ 2 / 2)) ^ 2 = (Y * θ) ^ 2 * (m : ℝ) ^ 4 / 4 := by ring
    rw [e] at hsq
    have : (X * Fm) ^ 2 * (2 * ((m : ℝ) + 4) - 13) ≤ (X * Fm) ^ 2 * (2 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have hYθ2 : (53.88 : ℝ) ^ 2 ≤ (Y * θ) ^ 2 := pow_le_pow_left₀ (by norm_num) hYθ 2
  have hX2 : X ^ 2 ≤ (4830 : ℝ) ^ 2 := pow_le_pow_left₀ hX0.le hX1 2
  have hm4 : 0 < (m : ℝ) ^ 4 := by positivity
  -- 1225 F² ≥ m³
  have hfin : (m : ℝ) ^ 3 ≤ (35 * Fm) ^ 2 := by
    have k1 : (53.88 : ℝ) ^ 2 * (m : ℝ) ^ 4 * 55 ≤ 8 * X ^ 2 * Fm ^ 2 * m := by nlinarith
    have k2 : 8 * X ^ 2 * Fm ^ 2 * m ≤ 8 * (4830 : ℝ) ^ 2 * Fm ^ 2 * m := by
      have : 0 ≤ Fm ^ 2 * m := by positivity
      nlinarith
    have k3 : (53.88 : ℝ) ^ 2 * (m : ℝ) ^ 4 * 55 ≤ 8 * (4830 : ℝ) ^ 2 * Fm ^ 2 * m := k1.trans k2
    have hm0 : (0 : ℝ) < m := by linarith
    have k4 : (53.88 : ℝ) ^ 2 * 55 * (m : ℝ) ^ 3 ≤ 8 * (4830 : ℝ) ^ 2 * Fm ^ 2 := by
      have : ((53.88 : ℝ) ^ 2 * 55 * (m : ℝ) ^ 3) * m ≤ (8 * (4830 : ℝ) ^ 2 * Fm ^ 2) * m := by
        nlinarith
      exact le_of_mul_le_mul_right this hm0
    have hm3 : 0 ≤ (m : ℝ) ^ 3 := by positivity
    nlinarith
  have := rpow32_le (Nat.cast_nonneg m) (by linarith) hfin
  linarith

end X2x3

theorem F_ge_main (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ ((3 : ℝ) / 2) / 35 ≤ (F m : ℝ) := by
  by_cases h : m ≤ 4900
  · exact X2x3.small_case m h
  · exact X2x3.large_case m (by omega)

/-- **Main theorem.** `F m ≥ m^{3/2}/35` for all `m ≥ 1`, i.e. `Claim` from `Statement.lean`. -/
theorem F_ge : Claim := fun m hm => F_ge_main m hm

#print axioms F_ge
