import X2x3.Bits

/-!
# Runs (finite zero-runs of the change word) of `3^t`, their bottoms, lifetimes and slope θ

`runN n v`: the change word of `n` has a finite zero-run whose top is `v` (i.e. `e_{v-1} = 0`, `e_v = 1`, `v ≥ 2`).
`botN n v`: its bottom (least `a ≥ 1` with zeros on `[a, v)`); the run is `[botN n v, v)`.
A track is a maximal sequence of consecutive rows `t` in which `run t v` holds (same `v`: tops are frozen).
`life t v` = remaining lifetime = number of consecutive rows from `t` on in which `run · v` holds.
-/

namespace X2x3
open Finset

def runN (n v : ℕ) : Prop := 2 ≤ v ∧ ¬ ech n (v - 1) ∧ ech n v

instance (n v : ℕ) : Decidable (runN n v) := by unfold runN; infer_instance

theorem exists_bot (n v : ℕ) : ∃ a, 1 ≤ a ∧ zerosOn n a v :=
  ⟨v + 1, by omega, fun i h1 h2 => by omega⟩

open Classical in
noncomputable def botN (n v : ℕ) : ℕ := Nat.find (exists_bot n v)

/-- θ = log₂ 3 -/
noncomputable def θ : ℝ := Real.log 3 / Real.log 2

def run (t v : ℕ) : Prop := runN (3 ^ t) v
instance (t v : ℕ) : Decidable (run t v) := by unfold run; infer_instance
noncomputable def bot (t v : ℕ) : ℕ := botN (3 ^ t) v
noncomputable def len (t v : ℕ) : ℕ := v - bot t v
def L (t : ℕ) : ℕ := Nat.size (3 ^ t)

open Classical in
noncomputable def life (t v : ℕ) : ℕ :=
  if h : ∃ k, ¬ run (t + k) v then Nat.find h else 0

/-! ### θ facts -/
set_option exponentiation.threshold 500 in
theorem θ_bounds : (1.584 : ℝ) ≤ θ ∧ θ ≤ 1.585 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 198 ≤ 3 ^ 125 by norm_num)
  have b := Real.log_le_log (by positivity) (show (3 : ℝ) ^ 200 ≤ 2 ^ 317 by norm_num)
  rw [Real.log_pow, Real.log_pow] at a b
  unfold θ
  constructor
  · rw [le_div_iff₀ h2]; push_cast at a; linarith
  · rw [div_le_iff₀ h2]; push_cast at b; linarith

theorem le_of_pow_le {a b k : ℕ} (h : 2 ^ a ≤ 3 ^ k * 2 ^ b) : (a : ℝ) ≤ k * θ + b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : ((2 : ℝ) ^ a) ≤ 3 ^ k * 2 ^ b := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
  have hθ : θ * Real.log 2 = Real.log 3 := by unfold θ; field_simp
  have : (a : ℝ) * Real.log 2 ≤ (k * θ + b) * Real.log 2 := by nlinarith
  exact le_of_mul_le_mul_right this h2

theorem lt_of_pow_lt {a b k : ℕ} (h : 3 ^ k * 2 ^ b < 2 ^ a) : (k : ℝ) * θ + b < a := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : (3 : ℝ) ^ k * 2 ^ b < 2 ^ a := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
  have hθ : θ * Real.log 2 = Real.log 3 := by unfold θ; field_simp
  have : (k * θ + b) * Real.log 2 < (a : ℝ) * Real.log 2 := by nlinarith
  exact lt_of_mul_lt_mul_right this h2.le

theorem ge_of_pow_le {a b k : ℕ} (h : 3 ^ k * 2 ^ b ≤ 2 ^ a) : (k : ℝ) * θ + b ≤ a := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : (3 : ℝ) ^ k * 2 ^ b ≤ 2 ^ a := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
  have hθ : θ * Real.log 2 = Real.log 3 := by unfold θ; field_simp
  have : (k * θ + b) * Real.log 2 ≤ (a : ℝ) * Real.log 2 := by nlinarith
  exact le_of_mul_le_mul_right this h2

/-! ### bottoms -/
theorem botN_spec (n v : ℕ) : 1 ≤ botN n v ∧ zerosOn n (botN n v) v := by
  classical
  have := Nat.find_spec (exists_bot n v)
  unfold botN
  convert this

theorem botN_le {n v a : ℕ} (ha : 1 ≤ a) (h : zerosOn n a v) : botN n v ≤ a := by
  classical
  unfold botN
  exact Nat.find_min' (exists_bot n v) ⟨ha, h⟩

theorem ech_botN_sub_one {n v : ℕ} (h2 : 2 ≤ botN n v) (hv : botN n v ≤ v) :
    ech n (botN n v - 1) := by
  classical
  by_contra hne
  have hz := (botN_spec n v).2
  have : zerosOn n (botN n v - 1) v := by
    intro i h1 h2
    by_cases hi : i = botN n v - 1
    · rw [hi]; exact hne
    · exact hz i (by omega) h2
  have := botN_le (n := n) (v := v) (a := botN n v - 1) (by omega) this
  omega

theorem botN_lt {n v : ℕ} (h : runN n v) : botN n v < v := by
  obtain ⟨hv, h1, _⟩ := h
  have : botN n v ≤ v - 1 := botN_le (by omega) (fun i a b => by
    have : i = v - 1 := by omega
    rw [this]; exact h1)
  omega

/-! ### residues of runs -/
theorem runN_resid {n v : ℕ} (h : runN n v) :
    ∃ s : ℤ, (n : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)] ∧ fits s (v - 1) := by
  obtain ⟨hv, h1, h2⟩ := h
  have hz : zerosOn n (v - 1) v := fun i a b => by
    have : i = v - 1 := by omega
    rw [this]; exact h1
  obtain ⟨s, hs, hf⟩ := fits_of_zerosOn (by omega) (by omega) hz
  rcases modEq_lift hs with h' | h'
  · exfalso
    have : (2 : ℤ) ^ (v - 1) ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_ech_of_fits (by omega) h' ⟨by linarith [hf.1], by linarith [hf.2]⟩ h2
  · exact ⟨s, by rw [add_comm (2 ^ v : ℤ) s]; exact h', hf⟩

theorem runN_of_resid {n v : ℕ} {s : ℤ} (hv : 2 ≤ v) (h : (n : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)])
    (hs : fits s (v - 1)) : runN n v := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have h2 : (2 : ℤ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have hP : (0 : ℤ) < 2 ^ w := by positivity
  refine ⟨hv, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    apply not_ech_of_fits (s := s) (by omega)
    · refine (h.of_dvd (pow_dvd_pow 2 (by omega))).trans ?_
      rw [Int.modEq_iff_dvd]; simp
    · exact ⟨hs1, hs2⟩
  · apply ech_of_mid (s := 2 ^ (w + 1) + s) (by omega) h <;> rw [h2] <;> linarith

theorem not_runN_step {n v : ℕ} {s : ℤ} (hv : 2 ≤ v) (h : (n : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)])
    (hs : fits s (v - 1)) (h3 : ¬ fits (3 * s) (v - 1)) : ¬ runN (3 * n) v := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hs h3
  unfold fits at hs h3
  obtain ⟨hs1, hs2⟩ := hs
  have h2 : (2 : ℤ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have hP : (0 : ℤ) < 2 ^ w := by positivity
  rintro ⟨_, hne, _⟩
  apply hne
  simp only [Nat.add_sub_cancel]
  have hm : ((3 * n : ℕ) : ℤ) ≡ 3 * s [ZMOD 2 ^ (w + 1)] := by
    refine ((modEq_three_mul h).of_dvd (pow_dvd_pow 2 (by omega))).trans ?_
    rw [Int.modEq_iff_dvd]; exact ⟨-3, by ring⟩
  by_cases hc : 2 ^ w ≤ 2 * (3 * s)
  · exact ech_of_mid (by omega) hm hc (by omega)
  · have hm' : ((3 * n : ℕ) : ℤ) ≡ 3 * s + 2 ^ (w + 1) [ZMOD 2 ^ (w + 1)] :=
      hm.trans (by rw [Int.modEq_iff_dvd]; simp)
    apply ech_of_mid (by omega) hm' <;> rw [h2] <;> omega

theorem botN_resid {n v : ℕ} {s : ℤ} (hn : n % 2 = 1) (hr : runN n v)
    (h : (n : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)]) (hs : fits s (v - 1)) :
    2 ^ botN n v ≤ 4 * s.natAbs ∧ 4 * s.natAbs ≤ 2 ^ (botN n v + 1) := by
  have hg1 := (botN_spec n v).1
  have hz := (botN_spec n v).2
  have hgv := botN_lt hr
  set g := botN n v with hgdef
  obtain ⟨s', hs', hf'⟩ := fits_of_zerosOn hg1 hgv.le hz
  have hsv : (n : ℤ) ≡ s [ZMOD 2 ^ v] := by
    refine (h.of_dvd (pow_dvd_pow 2 (by omega))).trans ?_
    rw [Int.modEq_iff_dvd]; simp
  have hpg : (2 : ℤ) ^ g ≤ 2 ^ (v - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpv : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hss : s = s' := by
    have hd : (2 : ℤ) ^ v ∣ s' - s := Int.ModEq.dvd (hsv.symm.trans hs')
    have := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt]; obtain ⟨a1, a2⟩ := hs; obtain ⟨b1, b2⟩ := hf'; constructor <;> linarith)
    linarith
  subst hss
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (n : ℤ) ≡ 2 ^ v + 0 [ZMOD 2] := h.of_dvd (dvd_pow_self 2 (by omega))
    have h2v : (2 : ℤ) ^ v + 0 ≡ 0 [ZMOD 2] := by
      rw [add_zero, Int.modEq_zero_iff_dvd]; exact dvd_pow_self 2 (by omega)
    have := this.trans h2v
    rw [Int.ModEq] at this
    omega
  have hlow : (2 : ℤ) ^ g ≤ 4 * |s| := by
    by_cases hg2 : 2 ≤ g
    · have hnf : ¬ fits s (g - 1) := by
        intro hf
        have := botN_le (n := n) (v := v) (a := g - 1) (by omega) (zerosOn_of_fits (by omega) hsv hf)
        omega
      unfold fits at hnf
      have hpg' : (2 : ℤ) ^ g = 2 * 2 ^ (g - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpg']
      rcases abs_cases s with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> push Not at hnf <;>
        by_contra hc <;> push Not at hc <;> omega
    · have : g = 1 := by omega
      rw [this]
      have : (1 : ℤ) ≤ |s| := Int.one_le_abs hs0
      norm_num; linarith
  have hup : 4 * |s| ≤ (2 : ℤ) ^ (g + 1) := by
    obtain ⟨a1, a2⟩ := hf'
    rw [pow_succ]
    rcases abs_cases s with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
  have hc : ((s.natAbs : ℕ) : ℤ) = |s| := Int.natCast_natAbs s
  constructor
  · have : ((2 ^ g : ℕ) : ℤ) ≤ ((4 * s.natAbs : ℕ) : ℤ) := by push_cast; exact hlow
    exact_mod_cast this
  · have : ((4 * s.natAbs : ℕ) : ℤ) ≤ ((2 ^ (g + 1) : ℕ) : ℤ) := by push_cast; exact hup
    exact_mod_cast this

/-- T2: the base of a newborn run consists of ones of the previous row. -/
theorem T2N {x v : ℕ} (hx : x % 2 = 1) (h3 : runN (3 * x) v) (h0 : ¬ runN x v) :
    ∀ i, botN (3 * x) v ≤ i → i < v → ech x i := by
  classical
  intro i hgi hiv
  by_contra hne
  have hg1 := (botN_spec (3 * x) v).1
  have hz3 := (botN_spec (3 * x) v).2
  set g := botN (3 * x) v with hgdef
  obtain ⟨hv2, _, hev⟩ := h3
  -- bottom of the zero-run of x containing i
  have hu1 := (botN_spec x (i + 1)).1
  have hzu := (botN_spec x (i + 1)).2
  set u0 := botN x (i + 1) with hu0def
  have hui : u0 ≤ i := botN_le (by omega) (fun j a b => by
    have : j = i := by omega
    rw [this]; exact hne)
  have hca : ech (3 * x) u0 := by
    apply CA_a hx hu1 (fun j a b => hzu j a (by omega))
    by_cases h1 : u0 = 1
    · exact Or.inl h1
    · exact Or.inr (ech_botN_sub_one (by omega) (by omega))
  have hug : u0 < g := by
    by_contra hc
    exact hz3 u0 (by omega) (by omega) hca
  by_cases hw : ∃ w, i < w ∧ w ≤ v ∧ ech x w
  · set w := Nat.find hw with hwdef
    obtain ⟨hiw, hwv, hew⟩ := Nat.find_spec hw
    have hzw : zerosOn x u0 w := by
      intro j a b
      by_cases hj : j ≤ i
      · exact hzu j a (by omega)
      · intro hej
        exact Nat.find_min hw (show j < w by omega) ⟨by omega, by omega, hej⟩
    by_cases hwv' : w < v
    · exact hz3 w (by omega) hwv' (CA_c hu1 (by omega) hzw hew)
    · have : w = v := by omega
      apply h0
      refine ⟨hv2, ?_, by rw [← this]; exact hew⟩
      exact hzw (v - 1) (by omega) (by omega)
  · push Not at hw
    have hzv : zerosOn x u0 (v + 1) := by
      intro j a b
      by_cases hj : j ≤ i
      · exact hzu j a (by omega)
      · exact hw j (by omega) (by omega)
    exact CA_b hu1 hzv v (by omega) (by omega) hev

/-! ### row-indexed facts -/
theorem odd3 (t : ℕ) : 3 ^ t % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem run_zero (v : ℕ) : ¬ run 0 v := by
  rintro ⟨hv, _, he⟩
  have := le_size_of_ech he
  simp at this
  omega

theorem run_le_L {t v : ℕ} (h : run t v) : v ≤ L t := by
  exact le_size_of_ech h.2.2

theorem L_le (t : ℕ) : L t ≤ 2 * t + 1 := by
  unfold L
  rw [Nat.size_le]
  calc 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by norm_num) t
    _ < 2 * 4 ^ t := by have : 0 < 4 ^ t := by positivity
                        omega
    _ = 2 ^ (2 * t + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

theorem L_upper (t : ℕ) : (L t : ℝ) ≤ θ * t + 1 := by
  have hpos : 0 < 3 ^ t := by positivity
  have hS : 1 ≤ L t := by
    unfold L; rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Nat.size_eq_zero] at h0; omega
  have hge : 2 ^ (L t - 1) ≤ 3 ^ t * 2 ^ 0 := by
    rw [pow_zero, mul_one]; exact Nat.lt_size.mp (by unfold L at *; omega)
  have := le_of_pow_le hge
  have hc : ((L t - 1 : ℕ) : ℝ) = (L t : ℝ) - 1 := by rw [Nat.cast_sub hS]; simp
  rw [hc] at this
  push_cast at this
  linarith

theorem L_lower (t : ℕ) : θ * t < L t := by
  have h : 3 ^ t * 2 ^ 0 < 2 ^ L t := by rw [pow_zero, mul_one]; exact Nat.lt_size_self _
  have := lt_of_pow_lt h
  push_cast at this
  linarith

theorem ech_L (t : ℕ) : ech (3 ^ t) (L t) := by
  exact ech_size (by positivity)

theorem zeros_of_run {t v i : ℕ} (h : bot t v ≤ i) (hi : i < v) : ¬ ech (3 ^ t) i := by
  exact (botN_spec (3 ^ t) v).2 i h hi

theorem one_le_bot (t v : ℕ) : 1 ≤ bot t v := by
  exact (botN_spec (3 ^ t) v).1

theorem bot_lt {t v : ℕ} (h : run t v) : bot t v < v := by
  exact botN_lt h

theorem cover {t i : ℕ} (hi : i ≤ L t) (he : ¬ ech (3 ^ t) i) :
    ∃ w, run t w ∧ bot t w ≤ i ∧ i < w := by
  classical
  have hi0 : i ≠ 0 := by
    rintro rfl; exact he (ech_zero_of_odd (odd3 t))
  have hiL : i ≠ L t := by rintro rfl; exact he (ech_L t)
  have hex : ∃ w, i < w ∧ ech (3 ^ t) w := ⟨L t, by omega, ech_L t⟩
  set w := Nat.find hex
  obtain ⟨hiw, hew⟩ := Nat.find_spec hex
  have hz : zerosOn (3 ^ t) i w := by
    intro j a b
    by_cases hj : j = i
    · rw [hj]; exact he
    · intro hej; exact Nat.find_min hex b ⟨by omega, hej⟩
  refine ⟨w, ⟨by omega, hz (w - 1) (by omega) (by omega), hew⟩, ?_, hiw⟩
  exact botN_le (by omega) hz

theorem T2 {b v : ℕ} (hb : 1 ≤ b) (h : run b v) (h0 : ¬ run (b - 1) v) :
    ∀ i, bot b v ≤ i → i < v → ech (3 ^ (b - 1)) i := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 ⊢
  unfold run at h h0
  unfold bot
  rw [pow_succ'] at h ⊢
  exact T2N (odd3 c) h h0

/-! ### lifetimes -/
theorem fits_of_fits_three {x : ℤ} {a : ℕ} (h : fits (3 * x) a) : fits x a := by
  obtain ⟨h1, h2⟩ := h
  rcases le_or_gt 0 x with hx | hx
  · constructor <;> nlinarith [show (0:ℤ) < 2 ^ a by positivity]
  · constructor <;> nlinarith [show (0:ℤ) < 2 ^ a by positivity]

theorem fits_abs {x : ℤ} {b : ℕ} (h : fits x b) : 2 * x.natAbs ≤ 2 ^ b := by
  obtain ⟨h1, h2⟩ := h
  have : (2 * x.natAbs : ℤ) ≤ 2 ^ b := by
    rw [Int.natCast_natAbs]; rcases abs_cases x with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
  exact_mod_cast this

theorem not_fits_abs {x : ℤ} {b : ℕ} (h : ¬ fits x b) : 2 ^ b ≤ 2 * x.natAbs := by
  unfold fits at h
  have : (2 : ℤ) ^ b ≤ 2 * x.natAbs := by
    rw [Int.natCast_natAbs]
    rcases abs_cases x with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> by_contra hc <;> push Not at hc <;>
      apply h <;> constructor <;> linarith
  exact_mod_cast this

theorem iter {t v : ℕ} {s : ℤ} (hv : 2 ≤ v) (h : ((3 ^ t : ℕ) : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)])
    (hs : fits s (v - 1)) : ∀ k, fits (3 ^ k * s) (v - 1) →
      ((3 ^ (t + k) : ℕ) : ℤ) ≡ 2 ^ v + 3 ^ k * s [ZMOD 2 ^ (v + 1)] ∧ run (t + k) v := by
  intro k
  induction k with
  | zero => intro _; simp only [pow_zero, one_mul, add_zero]; exact ⟨h, runN_of_resid hv h hs⟩
  | succ k ih =>
    intro hk
    have hk' : fits (3 ^ k * s) (v - 1) := fits_of_fits_three (by rw [← mul_assoc, ← pow_succ']; exact hk)
    obtain ⟨hc, _⟩ := ih hk'
    have hc' : ((3 ^ (t + (k + 1)) : ℕ) : ℤ) ≡ 2 ^ v + 3 ^ (k + 1) * s [ZMOD 2 ^ (v + 1)] := by
      rw [show t + (k + 1) = (t + k) + 1 by ring, show (3 : ℕ) ^ (t + k + 1) = 3 * 3 ^ (t + k) by ring]
      refine (modEq_three_mul hc).trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
    exact ⟨hc', runN_of_resid hv hc' hk⟩

theorem stop {t v k : ℕ} {s : ℤ} (hv : 2 ≤ v)
    (h : ((3 ^ (t + k) : ℕ) : ℤ) ≡ 2 ^ v + 3 ^ k * s [ZMOD 2 ^ (v + 1)])
    (hs : fits (3 ^ k * s) (v - 1)) (h3 : ¬ fits (3 ^ (k + 1) * s) (v - 1)) : ¬ run (t + (k + 1)) v := by
  unfold run
  rw [show t + (k + 1) = (t + k) + 1 by ring, pow_succ']
  exact not_runN_step hv h hs (by rw [← mul_assoc, ← pow_succ']; exact h3)

theorem run_resid {t v : ℕ} (h : run t v) :
    ∃ s : ℤ, ((3 ^ t : ℕ) : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)] ∧ fits s (v - 1) ∧
      2 ^ bot t v ≤ 4 * s.natAbs ∧ 4 * s.natAbs ≤ 2 ^ (bot t v + 1) := by
  obtain ⟨s, hs, hf⟩ := runN_resid h
  exact ⟨s, hs, hf, botN_resid (odd3 t) h hs hf⟩

theorem exists_not_run {t v : ℕ} (h : run t v) : ∃ k, ¬ run (t + k) v := by
  classical
  obtain ⟨s, hs, hf, hb, _⟩ := run_resid h
  have hv := h.1
  have hs0 : 1 ≤ s.natAbs := by
    have : 1 ≤ 2 ^ bot t v := Nat.one_le_two_pow
    omega
  have hex : ∃ k, ¬ fits (3 ^ k * s) (v - 1) := by
    refine ⟨v, fun hc => ?_⟩
    have h1 := fits_abs hc
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    simp only [Int.reduceAbs] at h1
    have h2 : 2 ^ (v - 1) < 3 ^ v := by
      calc 2 ^ (v - 1) < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ ≤ 3 ^ v := Nat.pow_le_pow_left (by norm_num) v
    have : 3 ^ v ≤ 3 ^ v * s.natAbs := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set k0 := Nat.find hex
  have hk0 : k0 ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h0] at this
    simp at this; exact this hf
  obtain ⟨j, hj⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
  have hfj : fits (3 ^ j * s) (v - 1) := by
    by_contra hc; exact Nat.find_min hex (show j < k0 by omega) hc
  have hnf : ¬ fits (3 ^ (j + 1) * s) (v - 1) := by rw [← hj]; exact Nat.find_spec hex
  exact ⟨j + 1, stop hv (iter hv hs hf j hfj).1 hfj hnf⟩

theorem life_spec {t v : ℕ} (h : run t v) :
    1 ≤ life t v ∧ (∀ k < life t v, run (t + k) v) ∧ ¬ run (t + life t v) v := by
  classical
  have e := exists_not_run h
  unfold life
  rw [dif_pos e]
  refine ⟨?_, fun k hk => ?_, Nat.find_spec e⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    have := Nat.find_spec e
    rw [h0, add_zero] at this
    exact this h
  · by_contra hc; exact Nat.find_min e hk hc

theorem life_shift {t v d : ℕ} (h : ∀ k ≤ d, run (t + k) v) :
    life t v = d + life (t + d) v := by
  classical
  have e := exists_not_run (t := t) (by simpa using h 0 (by omega))
  have e' := exists_not_run (h d le_rfl)
  unfold life
  rw [dif_pos e, dif_pos e']
  apply le_antisymm
  · apply Nat.find_min' e
    rw [← add_assoc]; exact Nat.find_spec e'
  · have hd : d < Nat.find e := by
      by_contra hc
      push Not at hc
      exact Nat.find_spec e (h _ hc)
    obtain ⟨j, hj⟩ : ∃ j, Nat.find e = d + j := ⟨Nat.find e - d, by omega⟩
    have : Nat.find e' ≤ j := Nat.find_min' e' (by
      have := Nat.find_spec e; rw [hj, ← add_assoc] at this; exact this)
    omega

theorem resid_life {t v : ℕ} {s : ℤ} (h : run t v)
    (hs : ((3 ^ t : ℕ) : ℤ) ≡ 2 ^ v + s [ZMOD 2 ^ (v + 1)]) (hf : fits s (v - 1)) :
    (∀ k < life t v, fits (3 ^ k * s) (v - 1)) ∧ ¬ fits (3 ^ life t v * s) (v - 1) := by
  obtain ⟨_, hrun, hnot⟩ := life_spec h
  have hv := h.1
  have key : ∀ k < life t v, fits (3 ^ k * s) (v - 1) := by
    intro k
    induction k with
    | zero => intro _; simpa using hf
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      by_contra hc
      exact stop hv (iter hv hs hf k hk').1 hk' hc (hrun (k + 1) hk)
  refine ⟨key, fun hc => hnot (iter hv hs hf _ hc).2⟩

/-- (HB2) -/
theorem HB2 {t v : ℕ} (h : run t v) :
    θ * ((life t v : ℝ) - 1) - 1 < len t v ∧ (len t v : ℝ) ≤ θ * life t v + 1 := by
  obtain ⟨s, hs, hf, hb1, hb2⟩ := run_resid h
  obtain ⟨hr1, _, _⟩ := life_spec h
  obtain ⟨hk, hnot⟩ := resid_life h hs hf
  set r := life t v
  set a := s.natAbs
  set g := bot t v
  have hgv : g < v := bot_lt h
  have hA := fits_abs (hk (r - 1) (by omega))
  have hB := not_fits_abs hnot
  rw [Int.natAbs_mul, Int.natAbs_pow] at hA hB
  simp only [Int.reduceAbs] at hA hB
  have hlen : (len t v : ℝ) = v - g := by unfold len; rw [Nat.cast_sub hgv.le]
  rw [hlen]
  constructor
  · have hp : 3 ^ (r - 1) * 2 ^ g ≤ 2 ^ v := by
      have hv1 : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [← pow_succ']; congr 1; omega
      calc 3 ^ (r - 1) * 2 ^ g ≤ 3 ^ (r - 1) * (4 * a) := Nat.mul_le_mul_left _ hb1
        _ = 2 * (2 * (3 ^ (r - 1) * a)) := by ring
        _ ≤ 2 * 2 ^ (v - 1) := Nat.mul_le_mul_left _ hA
        _ = 2 ^ v := hv1.symm
    have := ge_of_pow_le hp
    have hc : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hc] at this
    have hθ := θ_bounds
    nlinarith
  · have hp : 2 ^ (v + 1) ≤ 3 ^ r * 2 ^ (g + 2) := by
      have hv1 : 2 ^ (v + 1) = 4 * 2 ^ (v - 1) := by
        rw [show v + 1 = (v - 1) + 2 by omega, pow_add]; ring
      calc 2 ^ (v + 1) = 4 * 2 ^ (v - 1) := hv1
        _ ≤ 4 * (2 * (3 ^ r * a)) := Nat.mul_le_mul_left _ hB
        _ = 2 * 3 ^ r * (4 * a) := by ring
        _ ≤ 2 * 3 ^ r * 2 ^ (g + 1) := Nat.mul_le_mul_left _ hb2
        _ = 3 ^ r * 2 ^ (g + 2) := by ring
    have := le_of_pow_le hp
    push_cast at this
    linarith

/-- (HB1) for tracks -/
theorem HB1 {t v k : ℕ} (h : run t v) (hk : k < life t v) :
    (bot (t + k) v : ℝ) ≤ bot t v + θ * k + 1 := by
  obtain ⟨s, hs, hf, hb1, hb2⟩ := run_resid h
  obtain ⟨hk', _⟩ := resid_life h hs hf
  have hv := h.1
  obtain ⟨hc, hrun⟩ := iter hv hs hf k (hk' k hk)
  have hb := botN_resid (odd3 (t + k)) hrun hc (hk' k hk)
  rw [Int.natAbs_mul, Int.natAbs_pow] at hb
  simp only [Int.reduceAbs] at hb
  have hp : 2 ^ bot (t + k) v ≤ 3 ^ k * 2 ^ (bot t v + 1) := by
    calc 2 ^ bot (t + k) v ≤ 4 * (3 ^ k * s.natAbs) := hb.1
      _ = 3 ^ k * (4 * s.natAbs) := by ring
      _ ≤ 3 ^ k * 2 ^ (bot t v + 1) := Nat.mul_le_mul_left _ hb2
  have := le_of_pow_le hp
  push_cast at this
  linarith

/-- (HB1) for the top run -/
theorem HB1_top (t k : ℕ) : (L (t + k) : ℝ) ≤ L t + θ * k + 1 := by
  have hpos : 0 < 3 ^ (t + k) := by positivity
  have hS : 1 ≤ L (t + k) := by
    unfold L; rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Nat.size_eq_zero] at h0; omega
  have hge : 2 ^ (L (t + k) - 1) ≤ 3 ^ k * 2 ^ L t := by
    calc 2 ^ (L (t + k) - 1) ≤ 3 ^ (t + k) := Nat.lt_size.mp (by unfold L at *; omega)
      _ = 3 ^ k * 3 ^ t := by ring
      _ ≤ 3 ^ k * 2 ^ L t := Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  have := le_of_pow_le hge
  have hc : ((L (t + k) - 1 : ℕ) : ℝ) = (L (t + k) : ℝ) - 1 := by rw [Nat.cast_sub hS]; simp
  rw [hc] at this
  linarith

end X2x3
