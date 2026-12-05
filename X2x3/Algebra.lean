import Mathlib

/-!
# The recursion of Theorem pk-power, abstractly

A finite family of pairs `p` with current length `ℓ p` and remaining lifetime `r p`.
`G s = F + Σ ℓ - σ Σ (r - s)⁺` (the area with lifetimes cut off at `s`), `Q s = #{r ≥ s}`,
`S' s = F + Σ_{r < s} ℓ` (short area).  The square-root telescoping is done with squares.
-/

namespace X2x3
open Finset

set_option maxHeartbeats 2000000 in
theorem recursion {ι : Type*} (ps : Finset ι) (ℓ r : ι → ℕ) (F A σ : ℝ) (K J : ℕ)
    (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (hF : 0 ≤ F) (hA0 : 0 ≤ A)
    (hA : A ≤ F + ∑ p ∈ ps, (ℓ p : ℝ))
    (hHB : ∀ p ∈ ps, σ * ((r p : ℝ) - 1) - 1 < ℓ p ∧ (ℓ p : ℝ) ≤ σ * r p + 1)
    (hK : ∀ p ∈ ps, r p ≤ K)
    (hlayer : ∀ J' : ℕ, 2 ≤ J' →
      σ * J' * ((ps.filter (fun p => J' + 5 ≤ r p)).card : ℝ) ≤
        F + ∑ p ∈ ps.filter (fun p => r p < J'), (ℓ p : ℝ))
    (hcount : (ps.card : ℝ) ≤ F) (hJ : 15 ≤ J) (hJK : J ≤ K) :
    ((σ * J - 10 * σ - 4) * A) ^ 2 * (2 * J - 13) ≤
      ((σ * (J - 1) + 2) * (2 * σ * J - 10 * σ - 3) * F) ^ 2 * (2 * K - 13) := by
  classical
  set Q : ℕ → ℝ := fun s => ((ps.filter (fun p => s ≤ r p)).card : ℝ) with hQ
  set G : ℕ → ℝ := fun s => F + ∑ p ∈ ps, (ℓ p : ℝ) - σ * ∑ p ∈ ps, ((r p - s : ℕ) : ℝ) with hG
  set S : ℕ → ℝ := fun s => F + ∑ p ∈ ps.filter (fun p => r p < s), (ℓ p : ℝ) with hS
  have hQ0 : ∀ s, 0 ≤ Q s := fun s => by simp [hQ]
  have hQanti : ∀ s t, s ≤ t → Q t ≤ Q s := by
    intro s t hst
    simp only [hQ]
    exact_mod_cast Finset.card_le_card (fun p hp => by
      simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, le_trans hst hp.2⟩)
  -- G (s+1) = G s + σ Q (s+1)
  have hGstep : ∀ s, G (s + 1) = G s + σ * Q (s + 1) := by
    intro s
    simp only [hG, hQ]
    have : ∑ p ∈ ps, ((r p - s : ℕ) : ℝ) =
        ∑ p ∈ ps, ((r p - (s + 1) : ℕ) : ℝ) + ((ps.filter (fun p => s + 1 ≤ r p)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      split_ifs with h
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; simp
    rw [this]; ring
  have hGmono : ∀ s d, G s ≤ G (s + d) := by
    intro s d
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, hGstep]; nlinarith [hQ0 (s + d + 1)]
  have hGK : A ≤ G K := by
    have : ∑ p ∈ ps, ((r p - K : ℕ) : ℝ) = 0 := by
      apply Finset.sum_eq_zero; intro p hp; rw [Nat.sub_eq_zero_of_le (hK p hp)]; simp
    simp only [hG, this, mul_zero, sub_zero]; exact hA
  have hS0 : ∀ s, 0 ≤ S s := fun s => by
    simp only [hS]; have := Finset.sum_nonneg (s := ps.filter (fun p => r p < s))
      (f := fun p => (ℓ p : ℝ)) (fun p _ => Nat.cast_nonneg _)
    linarith
  -- difference G s - S s as a sum over long pairs
  have hdiff : ∀ s, G s - S s = ∑ p ∈ ps, (if s ≤ r p then ((ℓ p : ℝ) - σ * ((r p - s : ℕ) : ℝ)) else 0) := by
    intro s
    simp only [hG, hS]
    rw [Finset.sum_filter]
    have : ∑ p ∈ ps, (ℓ p : ℝ) - ∑ p ∈ ps, (if r p < s then (ℓ p : ℝ) else 0)
        - σ * ∑ p ∈ ps, ((r p - s : ℕ) : ℝ) =
        ∑ p ∈ ps, ((ℓ p : ℝ) - (if r p < s then (ℓ p : ℝ) else 0) - σ * ((r p - s : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [show F + ∑ p ∈ ps, (ℓ p : ℝ) - σ * ∑ p ∈ ps, ((r p - s : ℕ) : ℝ) -
        (F + ∑ p ∈ ps, (if r p < s then (ℓ p : ℝ) else 0)) =
        ∑ p ∈ ps, (ℓ p : ℝ) - ∑ p ∈ ps, (if r p < s then (ℓ p : ℝ) else 0)
        - σ * ∑ p ∈ ps, ((r p - s : ℕ) : ℝ) by ring, this]
    apply Finset.sum_congr rfl; intro p _
    split_ifs with h1 h2 h2
    · omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
    · ring
    · omega
  have hQsum : ∀ s (c : ℝ), c * Q s = ∑ p ∈ ps, (if s ≤ r p then c else 0) := by
    intro s c
    simp only [hQ]; rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
  -- H1 right: S s + (σ s - σ - 1) Q s ≤ G s
  have hH1R : ∀ s : ℕ, S s + (σ * s - σ - 1) * Q s ≤ G s := by
    intro s
    have h1 := hdiff s
    have h2 := hQsum s (σ * s - σ - 1)
    have : (σ * s - σ - 1) * Q s ≤ G s - S s := by
      rw [h1, h2]
      apply Finset.sum_le_sum; intro p hp
      split_ifs with h
      · have := (hHB p hp).1
        rw [Nat.cast_sub h]; nlinarith
      · exact le_refl _
    linarith
  -- H1 left: G s - (σ s + 1) Q s ≤ S s
  have hH1L : ∀ s : ℕ, G s - (σ * s + 1) * Q s ≤ S s := by
    intro s
    have h1 := hdiff s
    have h2 := hQsum s (σ * s + 1)
    have : G s - S s ≤ (σ * s + 1) * Q s := by
      rw [h1, h2]
      apply Finset.sum_le_sum; intro p hp
      split_ifs with h
      · have := (hHB p hp).2
        rw [Nat.cast_sub h]; nlinarith
      · exact le_refl _
    linarith
  have hG0 : ∀ s : ℕ, 2 ≤ s → 0 ≤ G s := by
    intro s hs
    have h := hH1R s
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have ha : 0 ≤ σ * s - σ - 1 := by nlinarith
    have := mul_nonneg ha (hQ0 s)
    linarith [hS0 s]
  -- H2: (2σn - 3) Q (n+5) ≤ G n for n ≥ 2
  have hH2 : ∀ n : ℕ, 2 ≤ n → (2 * σ * n - 3) * Q (n + 5) ≤ G n := by
    intro n hn
    have hl := hlayer n hn
    have hr := hH1R n
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hq := hQanti n (n + 5) (by omega)
    have hq5 := hQ0 (n + 5)
    have ha : 0 ≤ σ * n - σ - 1 := by nlinarith
    have : (σ * n - 3) * Q (n + 5) ≤ (σ * n - σ - 1) * Q n := by
      calc (σ * n - 3) * Q (n + 5) ≤ (σ * n - σ - 1) * Q (n + 5) := by nlinarith
        _ ≤ (σ * n - σ - 1) * Q n := mul_le_mul_of_nonneg_left hq ha
    change σ * n * Q (n + 5) ≤ S n at hl
    nlinarith
  -- step: σ (2s - 13) Q s ≤ G s for s ≥ 7
  have hstep : ∀ s : ℕ, 7 ≤ s → σ * (2 * s - 13) * Q s ≤ G s := by
    intro s hs
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 5 := ⟨s - 5, by omega⟩
    have h := hH2 n (by omega)
    have hm := hGmono n 5
    have hq := hQ0 (n + 5)
    push_cast
    nlinarith
  -- telescoping with squares
  have htel : ∀ d : ℕ, d ≤ K - J →
      G K ^ 2 * (2 * ((K - d : ℕ) : ℝ) - 13) ≤ G (K - d) ^ 2 * (2 * K - 13) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      set s := K - d with hsdef
      have hs1 : K - (d + 1) + 1 = s := by omega
      have hs16 : 16 ≤ s := by omega
      have hsR : (16 : ℝ) ≤ s := by exact_mod_cast hs16
      have hc : ((K - (d + 1) : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [show K - (d + 1) = s - 1 by omega, Nat.cast_sub (by omega)]; simp
      rw [hc]
      have hGs := hGstep (K - (d + 1))
      rw [hs1] at hGs
      have hst := hstep s (by omega)
      have hGs0 := hG0 s (by omega)
      have hKR : (16 : ℝ) ≤ K := by
        have : 16 ≤ K := by omega
        exact_mod_cast this
      set g := G (K - (d + 1))
      set gs := G s
      set q := Q s
      -- g * (2s - 13) ≥ gs * (2s - 14) ≥ 0
      have h1 : gs * (2 * s - 14) ≤ g * (2 * s - 13) := by nlinarith
      have h2 : 0 ≤ gs * (2 * s - 14) := by nlinarith
      have h3 : (gs * (2 * s - 14)) ^ 2 ≤ (g * (2 * s - 13)) ^ 2 := pow_le_pow_left₀ h2 h1 2
      have h4 : gs ^ 2 * ((2 * s - 15) * (2 * s - 13)) ≤ gs ^ 2 * (2 * s - 14) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); nlinarith
      have h5 : gs ^ 2 * (2 * s - 15) ≤ g ^ 2 * (2 * s - 13) := by
        have hpos : (0 : ℝ) < 2 * s - 13 := by linarith
        have : gs ^ 2 * (2 * s - 15) * (2 * s - 13) ≤ g ^ 2 * (2 * s - 13) * (2 * s - 13) := by
          nlinarith
        exact le_of_mul_le_mul_right this hpos
      have hKpos : (0 : ℝ) ≤ 2 * K - 13 := by linarith
      have hspos : (0 : ℝ) < 2 * s - 13 := by linarith
      have h6 : G K ^ 2 * (2 * s - 13) * (2 * s - 15) ≤ g ^ 2 * (2 * K - 13) * (2 * s - 13) := by
        have := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 2 * s - 15 by linarith)
        have h5' := mul_le_mul_of_nonneg_right h5 hKpos
        nlinarith
      have h7 : G K ^ 2 * (2 * (s - 1) - 13) * (2 * s - 13) ≤ g ^ 2 * (2 * K - 13) * (2 * s - 13) := by
        nlinarith
      exact le_of_mul_le_mul_right h7 hspos
  have hGJ := htel (K - J) le_rfl
  rw [show K - (K - J) = J by omega] at hGJ
  have hJR : (15 : ℝ) ≤ J := by exact_mod_cast hJ
  have hKJ : (J : ℝ) ≤ K := by exact_mod_cast hJK
  -- final step at scale J
  have hQJ : (2 * σ * J - 10 * σ - 3) * Q J ≤ G J := by
    have h := hH2 (J - 5) (by omega)
    rw [show J - 5 + 5 = J by omega] at h
    have hm := hGmono (J - 5) 5
    rw [show J - 5 + 5 = J by omega] at hm
    have hc : ((J - 5 : ℕ) : ℝ) = (J : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at h
    nlinarith
  have hSJ : S J ≤ (σ * (J - 1) + 2) * F := by
    show F + ∑ p ∈ ps.filter (fun p => r p < J), (ℓ p : ℝ) ≤ _
    have h1 : ∑ p ∈ ps.filter (fun p => r p < J), (ℓ p : ℝ) ≤
        ∑ p ∈ ps.filter (fun p => r p < J), (σ * (J - 1) + 1) := by
      apply Finset.sum_le_sum; intro p hp
      rw [Finset.mem_filter] at hp
      have := (hHB p hp.1).2
      have : (r p : ℝ) ≤ J - 1 := by
        have h' : r p + 1 ≤ J := by have := hp.2; omega
        have : ((r p + 1 : ℕ) : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr h'
        push_cast at this; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ σ)
      linarith
    have h2 : ((ps.filter (fun p => r p < J)).card : ℝ) ≤ ps.card := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h3 : (0 : ℝ) ≤ σ * (J - 1) + 1 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right (h2.trans hcount) h3
    linarith
  have hD : 0 < 2 * σ * J - 10 * σ - 3 := by nlinarith
  have hE : 0 ≤ σ * J - 10 * σ - 4 := by nlinarith
  have hfin : (σ * J - 10 * σ - 4) * G J ≤ (σ * (J - 1) + 2) * (2 * σ * J - 10 * σ - 3) * F := by
    have h := hH1L J
    have hQ := hQ0 J
    have : (2 * σ * J - 10 * σ - 3) * S J ≥ (σ * J - 10 * σ - 4) * G J := by
      nlinarith
    nlinarith
  have hGJ0 := hG0 J (by omega)
  have hsq : ((σ * J - 10 * σ - 4) * G J) ^ 2 ≤ ((σ * (J - 1) + 2) * (2 * σ * J - 10 * σ - 3) * F) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hE hGJ0) hfin 2
  have hAG : A ^ 2 ≤ G K ^ 2 := pow_le_pow_left₀ hA0 hGK 2
  have hJ13 : (0 : ℝ) ≤ 2 * J - 13 := by linarith
  have hK13 : (0 : ℝ) ≤ 2 * K - 13 := by linarith
  calc ((σ * J - 10 * σ - 4) * A) ^ 2 * (2 * J - 13)
      = (σ * J - 10 * σ - 4) ^ 2 * (A ^ 2 * (2 * J - 13)) := by ring
    _ ≤ (σ * J - 10 * σ - 4) ^ 2 * (G K ^ 2 * (2 * J - 13)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hAG hJ13
    _ ≤ (σ * J - 10 * σ - 4) ^ 2 * (G J ^ 2 * (2 * K - 13)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); exact hGJ
    _ = ((σ * J - 10 * σ - 4) * G J) ^ 2 * (2 * K - 13) := by ring
    _ ≤ ((σ * (J - 1) + 2) * (2 * σ * J - 10 * σ - 3) * F) ^ 2 * (2 * K - 13) :=
        mul_le_mul_of_nonneg_right hsq hK13

end X2x3
