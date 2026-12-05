import X2x3.Runs

/-!
# Pairs, the covering inequality, and the lifetime layer lemma (Lemma pk-layer2 with σ = θ)
-/

namespace X2x3
open Finset

/-- pairs `(t, v)`: row `t < m` has a finite zero-run with top `v`. -/
def pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range (2 * m + 2))).filter (fun p => run p.1 p.2)

/-- the ones of the change words in the region `Z_m`. -/
def onesM (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range (2 * m + 2))).filter (fun p => p.2 ≤ L p.1 ∧ ech (3 ^ p.1) p.2)

/-- `|Z_m|` -/
def Aarea (m : ℕ) : ℕ := ∑ t ∈ range m, (L t + 1)

theorem card_filter_prod (s : Finset ℕ) (B : ℕ) (p : ℕ → ℕ → Prop) [∀ a b, Decidable (p a b)] :
    ((s ×ˢ range B).filter (fun q => p q.1 q.2)).card = ∑ t ∈ s, ((range B).filter (p t)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.card_filter]

theorem L_lt (m t : ℕ) (ht : t < m) : L t < 2 * m + 2 := by
  have := L_le t; omega

/-- the region `Z_m` -/
def Zm (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range (2 * m + 2))).filter (fun p => p.2 ≤ L p.1)

theorem card_Zm (m : ℕ) : (Zm m).card = Aarea m := by
  unfold Zm Aarea
  rw [card_filter_prod (range m) (2 * m + 2) (fun t i => i ≤ L t)]
  apply Finset.sum_congr rfl; intro t ht
  rw [Finset.mem_range] at ht
  have := L_lt m t ht
  rw [show (range (2 * m + 2)).filter (fun i => i ≤ L t) = range (L t + 1) by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  simp

/-- the cells of the run `p = (t, v)`: positions `[bot, v)` in row `t`. -/
noncomputable def cells (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Ico (bot p.1 p.2) p.2).image (fun i => (p.1, i))

theorem card_cells (p : ℕ × ℕ) : (cells p).card ≤ len p.1 p.2 := by
  unfold cells len
  exact Finset.card_image_le.trans (by simp)

theorem card_onesM (m : ℕ) : (onesM m).card = F m := by
  unfold onesM F
  rw [card_filter_prod (range m) (2 * m + 2) (fun t i => i ≤ L t ∧ ech (3 ^ t) i)]
  apply Finset.sum_congr rfl; intro t ht
  rw [Finset.mem_range] at ht
  have := L_lt m t ht
  rw [changes_eq]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]
  unfold L at this
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by unfold L at h1; omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by unfold L; omega, h2⟩

theorem cover_card (m : ℕ) : Aarea m ≤ F m + ∑ p ∈ pairs m, len p.1 p.2 := by
  classical
  rw [← card_Zm]
  have hsub : Zm m ⊆ onesM m ∪ (pairs m).biUnion cells := by
    intro q hq
    unfold Zm at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨ht, hi⟩, hL⟩ := hq
    by_cases he : ech (3 ^ q.1) q.2
    · apply Finset.mem_union_left
      unfold onesM
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ht, hi⟩, hL, he⟩
    · apply Finset.mem_union_right
      obtain ⟨w, hw, hb, hiw⟩ := cover hL he
      rw [Finset.mem_biUnion]
      refine ⟨(q.1, w), ?_, ?_⟩
      · unfold pairs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨ht, by have := run_le_L hw; have := L_lt m q.1 ht; omega⟩, hw⟩
      · unfold cells
        rw [Finset.mem_image]
        exact ⟨q.2, Finset.mem_Ico.mpr ⟨hb, hiw⟩, rfl⟩
  calc (Zm m).card ≤ (onesM m ∪ (pairs m).biUnion cells).card := Finset.card_le_card hsub
    _ ≤ (onesM m).card + ((pairs m).biUnion cells).card := Finset.card_union_le _ _
    _ ≤ F m + ∑ p ∈ pairs m, len p.1 p.2 := by
        rw [card_onesM]
        apply Nat.add_le_add_left
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p _ => card_cells p))

theorem card_pairs_le (m : ℕ) : (pairs m).card ≤ F m := by
  rw [← card_onesM]
  apply Finset.card_le_card
  intro p hp
  unfold pairs at hp; unfold onesM
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, run_le_L hp.2, hp.2.2.2⟩

theorem life_le {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs m) : life p.1 p.2 ≤ m + 4 := by
  unfold pairs at hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨ht, _⟩, hr⟩ := hp
  have h2 := (HB2 hr).1
  have hlen : len p.1 p.2 + 1 ≤ L p.1 := by
    have := run_le_L hr; have := one_le_bot p.1 p.2; have := bot_lt hr; unfold len; omega
  have hlenR : (len p.1 p.2 : ℝ) + 1 ≤ L p.1 := by exact_mod_cast hlen
  have hU := L_upper p.1
  have hθ := θ_bounds
  have : (life p.1 p.2 : ℝ) < p.1 + 2 := by
    by_contra hc; push Not at hc; nlinarith
  have : life p.1 p.2 < p.1 + 2 := by exact_mod_cast this
  omega

/-! ### Tracks and the windows `Λ(P)` -/

/-- tracks born in a row `< m`, as pairs `(b, v)` (birth row, top). -/
def tracks (m : ℕ) : Finset (ℕ × ℕ) := (pairs m).filter (fun p => ¬ run (p.1 - 1) p.2)

/-- the stack of `J` windows below the base of the track `P = (b, v)`:
rows `b - j` (`1 ≤ j ≤ J`), columns `u + θ(J-j) + 1 ≤ y < v - θ(j-1) - 1`, `u` the bottom of the base. -/
noncomputable def Lam (J : ℕ) (P : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Ico (P.1 - J) P.1) ×ˢ (range P.2)).filter (fun q =>
    (bot P.1 P.2 : ℝ) + θ * ((J : ℝ) - ((P.1 - q.1 : ℕ) : ℝ)) + 1 ≤ q.2 ∧
      (q.2 : ℝ) + θ * (((P.1 - q.1 : ℕ) : ℝ) - 1) + 1 < P.2)

theorem mem_tracks {m : ℕ} {P : ℕ × ℕ} (hP : P ∈ tracks m) :
    run P.1 P.2 ∧ 1 ≤ P.1 ∧ P.1 < m ∧ ¬ run (P.1 - 1) P.2 := by
  unfold tracks pairs at hP
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hP
  obtain ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ := hP
  refine ⟨h2, ?_, h1, h3⟩
  by_contra h0
  have : P.1 = 0 := by omega
  rw [this] at h2; exact run_zero _ h2

theorem mem_Lam {J : ℕ} {P q : ℕ × ℕ} (hq : q ∈ Lam J P) :
    1 ≤ P.1 - q.1 ∧ P.1 - q.1 ≤ J ∧ q.1 < P.1 ∧
    (bot P.1 P.2 : ℝ) + θ * ((J : ℝ) - ((P.1 - q.1 : ℕ) : ℝ)) + 1 ≤ q.2 ∧
      (q.2 : ℝ) + θ * (((P.1 - q.1 : ℕ) : ℝ) - 1) + 1 < P.2 := by
  unfold Lam at hq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hq
  obtain ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩ := hq
  exact ⟨by omega, by omega, h2, h3, h4⟩

/-- the base of a track: ones of the previous row, so `v - 1 ≤ L (b-1)`. -/
theorem base_le {m : ℕ} {P : ℕ × ℕ} (hP : P ∈ tracks m) : P.2 - 1 ≤ L (P.1 - 1) := by
  obtain ⟨hr, hb, _, h0⟩ := mem_tracks hP
  have := T2 hb hr h0 (P.2 - 1) (by have := bot_lt hr; omega) (by have := hr.1; omega)
  exact le_size_of_ech this

/-- (a) of the lifetime layer lemma: a nonempty window stack forces `J < b` and `life ≥ J`. -/
theorem Lam_facts {m J : ℕ} {P q : ℕ × ℕ} (hP : P ∈ tracks m) (hq : q ∈ Lam J P) :
    J < P.1 ∧ J ≤ life P.1 P.2 ∧ θ * ((J : ℝ) - 1) + 2 < (P.2 : ℝ) - bot P.1 P.2 := by
  obtain ⟨hj1, hjJ, _, c1, c2⟩ := mem_Lam hq
  obtain ⟨hr, hb, _, _⟩ := mem_tracks hP
  have hθ := θ_bounds
  have hj1R : (1 : ℝ) ≤ ((P.1 - q.1 : ℕ) : ℝ) := by exact_mod_cast hj1
  have hsum : θ * ((J : ℝ) - 1) + 2 < (P.2 : ℝ) - bot P.1 P.2 := by nlinarith
  refine ⟨?_, ?_, hsum⟩
  · have hbase := base_le hP
    have hu := one_le_bot P.1 P.2
    have hU := L_upper (P.1 - 1)
    have hc : ((P.1 - 1 : ℕ) : ℝ) = (P.1 : ℝ) - 1 := by rw [Nat.cast_sub hb]; simp
    rw [hc] at hU
    have h1 : (P.2 : ℝ) - bot P.1 P.2 ≤ L (P.1 - 1) := by
      have : P.2 ≤ L (P.1 - 1) + bot P.1 P.2 := by omega
      have : (P.2 : ℝ) ≤ L (P.1 - 1) + bot P.1 P.2 := by exact_mod_cast this
      linarith
    by_contra hc
    push Not at hc
    have : (P.1 : ℝ) ≤ J := by exact_mod_cast hc
    nlinarith
  · have h2 := (HB2 hr).2
    have hlen : (len P.1 P.2 : ℝ) = (P.2 : ℝ) - bot P.1 P.2 := by
      unfold len; rw [Nat.cast_sub (bot_lt hr).le]
    rw [hlen] at h2
    by_contra hc
    push Not at hc
    have : (life P.1 P.2 : ℝ) + 1 ≤ J := by exact_mod_cast hc
    nlinarith

/-- the short cells: ones, and cells of runs with remaining lifetime `< J`. -/
noncomputable def shortSet (J m : ℕ) : Finset (ℕ × ℕ) :=
  onesM m ∪ ((pairs m).filter (fun p => life p.1 p.2 < J)).biUnion cells

theorem card_shortSet (J m : ℕ) :
    ((shortSet J m).card : ℝ) ≤ (F m : ℝ) + ∑ p ∈ (pairs m).filter (fun p => life p.1 p.2 < J),
      (len p.1 p.2 : ℝ) := by
  classical
  have h : (shortSet J m).card ≤ F m + ∑ p ∈ (pairs m).filter (fun p => life p.1 p.2 < J), len p.1 p.2 := by
    unfold shortSet
    calc _ ≤ (onesM m).card + (((pairs m).filter (fun p => life p.1 p.2 < J)).biUnion cells).card :=
          Finset.card_union_le _ _
      _ ≤ _ := by
          rw [card_onesM]
          apply Nat.add_le_add_left
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p _ => card_cells p))
  exact_mod_cast h

/-- (b) of the lifetime layer lemma: window cells are short. -/
theorem Lam_sub {m J : ℕ} {P : ℕ × ℕ} (hP : P ∈ tracks m) : Lam J P ⊆ shortSet J m := by
  classical
  intro q hq
  obtain ⟨hJb, hlife, _⟩ := Lam_facts hP hq
  obtain ⟨hj1, hjJ, hqb, c1, c2⟩ := mem_Lam hq
  obtain ⟨hr, hb, hbm, h0⟩ := mem_tracks hP
  have hθ := θ_bounds
  set b := P.1 with hbdef
  set v := P.2 with hvdef
  set j := b - q.1 with hjdef
  set ρ := q.1 with hρdef
  set y := q.2 with hydef
  have hρb : ρ + (j - 1) = b - 1 := by omega
  have hρm : ρ < m := by omega
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjJR : (j : ℝ) ≤ J := by exact_mod_cast hjJ
  have hθJ : 0 ≤ θ * ((J : ℝ) - j) := mul_nonneg (by linarith [hθ.1]) (by linarith)
  have hjc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; simp
  -- the cell lies below the top edge of row ρ
  have hyL : y ≤ L ρ := by
    by_contra hc
    push Not at hc
    have htop := HB1_top ρ (j - 1)
    rw [hρb, hjc] at htop
    have hbase := base_le hP
    have h1 : (L ρ : ℝ) + 1 ≤ y := by exact_mod_cast hc
    have h2 : ((v - 1 : ℕ) : ℝ) ≤ L (b - 1) := by exact_mod_cast hbase
    rw [Nat.cast_sub (by have := hr.1; omega)] at h2
    push_cast at h2
    linarith
  have hyB : y < 2 * m + 2 := by have := L_lt m ρ hρm; omega
  by_cases he : ech (3 ^ ρ) y
  · apply Finset.mem_union_left
    unfold onesM
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hρm, hyB⟩, hyL, he⟩
  · apply Finset.mem_union_right
    obtain ⟨w, hw, hbw, hyw⟩ := cover hyL he
    rw [Finset.mem_biUnion]
    refine ⟨(ρ, w), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold pairs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hρm, by have := run_le_L hw; have := L_lt m ρ hρm; omega⟩, hw⟩
      · -- the run (ρ, w) dies before row b - 1
        by_contra hc
        push Not at hc
        have hk : j - 1 < life ρ w := by omega
        have hrun := (life_spec hw).2.1 (j - 1) hk
        have hB1 := HB1 hw hk
        rw [hρb, hjc] at hB1
        rw [hρb] at hrun
        have hbwR : (bot ρ w : ℝ) ≤ y := by exact_mod_cast hbw
        -- bottom of the run in row b-1 is below v
        have hlt : bot (b - 1) w < v := by
          have : (bot (b - 1) w : ℝ) < v := by nlinarith
          exact_mod_cast this
        set i := max (bot b v) (bot (b - 1) w)
        have hiv : i < v := max_lt (bot_lt hr) hlt
        have hiw : i < w := max_lt (by
          have : (bot b v : ℝ) < y := by nlinarith
          have : bot b v < y := by exact_mod_cast this
          omega) (bot_lt hrun)
        have hz := zeros_of_run (t := b - 1) (v := w) (i := i) (le_max_right _ _) hiw
        exact hz (T2 hb hr h0 i (le_max_left _ _) hiv)
    · unfold cells
      rw [Finset.mem_image]
      exact ⟨y, Finset.mem_Ico.mpr ⟨hbw, hyw⟩, rfl⟩

/-- (c), same birth row: distinct runs of one row are disjoint. -/
theorem Lam_disj_same {m J : ℕ} {P P' q : ℕ × ℕ} (hP : P ∈ tracks m) (hP' : P' ∈ tracks m)
    (hb : P.1 = P'.1) (hv : P.2 < P'.2) (hq : q ∈ Lam J P) (hq' : q ∈ Lam J P') : False := by
  obtain ⟨hj1, hjJ, _, c1, c2⟩ := mem_Lam hq
  obtain ⟨hj1', hjJ', _, c1', c2'⟩ := mem_Lam hq'
  obtain ⟨hr, _, _, _⟩ := mem_tracks hP
  have hθ := θ_bounds
  have hJR : ((P.1 - q.1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hjJ
  have hJR' : ((P'.1 - q.1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hjJ'
  have hjR : (1 : ℝ) ≤ ((P.1 - q.1 : ℕ) : ℝ) := by exact_mod_cast hj1
  have hu' : bot P'.1 P'.2 ≤ q.2 := by
    have : (bot P'.1 P'.2 : ℝ) ≤ q.2 := by nlinarith
    exact_mod_cast this
  have hyv : q.2 < P.2 := by
    have : (q.2 : ℝ) < P.2 := by nlinarith
    exact_mod_cast this
  have := zeros_of_run (t := P'.1) (v := P'.2) (i := P.2) (by omega) hv
  rw [← hb] at this
  exact this hr.2.2

/-- (c), different birth rows `b < b'`. -/
theorem Lam_disj_lt {m J : ℕ} {P P' q : ℕ × ℕ} (hP : P ∈ tracks m) (hP' : P' ∈ tracks m)
    (hb : P.1 < P'.1) (hq : q ∈ Lam J P) (hq' : q ∈ Lam J P') : False := by
  obtain ⟨hj1, hjJ, hqb, c1, c2⟩ := mem_Lam hq
  obtain ⟨hj1', hjJ', hqb', c1', c2'⟩ := mem_Lam hq'
  obtain ⟨_, hlife, _⟩ := Lam_facts hP hq
  obtain ⟨hr, hb1, _, _⟩ := mem_tracks hP
  obtain ⟨hr', hb1', _, h0'⟩ := mem_tracks hP'
  have hθ := θ_bounds
  set d := P'.1 - 1 - P.1 with hd
  have hdJ : d < life P.1 P.2 := by omega
  have hB1 := HB1 hr hdJ
  have hdc : P.1 + d = P'.1 - 1 := by omega
  rw [hdc] at hB1
  -- d ≤ J - j - 1 with j = P.1 - q.1
  have hdR : (d : ℝ) + 1 ≤ (J : ℝ) - ((P.1 - q.1 : ℕ) : ℝ) := by
    have : d + 1 + (P.1 - q.1) ≤ J := by omega
    have : ((d + 1 + (P.1 - q.1) : ℕ) : ℝ) ≤ J := by exact_mod_cast this
    push_cast at this; linarith
  have hlt : bot (P'.1 - 1) P.2 ≤ q.2 := by
    have : (bot (P'.1 - 1) P.2 : ℝ) < q.2 := by nlinarith
    have : bot (P'.1 - 1) P.2 < q.2 := by exact_mod_cast this
    omega
  have hjR : (1 : ℝ) ≤ ((P.1 - q.1 : ℕ) : ℝ) := by exact_mod_cast hj1
  have hyv : q.2 < P.2 := by
    have : (q.2 : ℝ) < P.2 := by nlinarith
    exact_mod_cast this
  have hz := zeros_of_run (t := P'.1 - 1) hlt hyv
  have hJR' : ((P'.1 - q.1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hjJ'
  have hjR' : (1 : ℝ) ≤ ((P'.1 - q.1 : ℕ) : ℝ) := by exact_mod_cast hj1'
  have hu' : bot P'.1 P'.2 ≤ q.2 := by
    have : (bot P'.1 P'.2 : ℝ) ≤ q.2 := by nlinarith
    exact_mod_cast this
  have hyv' : q.2 < P'.2 := by
    have : (q.2 : ℝ) < P'.2 := by nlinarith
    exact_mod_cast this
  exact hz (T2 hb1' hr' h0' q.2 hu' hyv')

theorem Lam_disj {m J : ℕ} : ((tracks m : Set (ℕ × ℕ))).PairwiseDisjoint (Lam J) := by
  intro P hP P' hP' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q hq hq'
  rcases lt_trichotomy P.1 P'.1 with h | h | h
  · exact Lam_disj_lt hP hP' h hq hq'
  · rcases lt_trichotomy P.2 P'.2 with h2 | h2 | h2
    · exact Lam_disj_same hP hP' h h2 hq hq'
    · exact hne (Prod.ext h h2)
    · exact Lam_disj_same hP' hP h.symm h2 hq' hq
  · exact Lam_disj_lt hP' hP h hq' hq

/-- a real interval `[α, β)` with `α ≥ 0` contains at least `β - α - 1` integers. -/
theorem count_ge {α β : ℝ} {N : ℕ} (p : ℕ → Prop) [DecidablePred p] (hα : 0 ≤ α) (hβ : β ≤ N)
    (hp : ∀ y : ℕ, α ≤ y → (y : ℝ) < β → p y) :
    β - α - 1 ≤ (((range N).filter p).card : ℝ) := by
  have hsub : Ico ⌈α⌉₊ ⌈β⌉₊ ⊆ (range N).filter p := by
    intro y hy
    rw [Finset.mem_Ico] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    have h1 : α ≤ y := (Nat.ceil_le).mp hy.1
    have h2 : (y : ℝ) < β := Nat.lt_ceil.mp hy.2
    have h3 : ⌈β⌉₊ ≤ N := Nat.ceil_le.mpr hβ
    exact ⟨by omega, hp y h1 h2⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hb := Nat.le_ceil β
  have ha := Nat.ceil_lt_add_one hα
  by_cases h : ⌈α⌉₊ ≤ ⌈β⌉₊
  · have : ((⌈β⌉₊ - ⌈α⌉₊ : ℕ) : ℝ) ≤ (((range N).filter p).card : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub h] at this
    linarith
  · push Not at h
    have : (⌈β⌉₊ : ℝ) < ⌈α⌉₊ := by exact_mod_cast h
    have : (0 : ℝ) ≤ (((range N).filter p).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- (d) of the lifetime layer lemma: `|Λ(P)| ≥ θ J (τ_P - J - 4)⁺`. -/
theorem Lam_card {m J : ℕ} {P : ℕ × ℕ} (hP : P ∈ tracks m) :
    θ * J * ((life P.1 P.2 - J - 4 : ℕ) : ℝ) ≤ ((Lam J P).card : ℝ) := by
  classical
  by_cases hl : J + 5 ≤ life P.1 P.2
  swap
  · rw [show life P.1 P.2 - J - 4 = 0 by omega]; simp
  obtain ⟨hr, hb, _, _⟩ := mem_tracks hP
  have hθ := θ_bounds
  set b := P.1 with hbdef
  set v := P.2 with hvdef
  set τ := life b v with hτ
  set u := bot b v with hudef
  have huv := bot_lt hr
  have hu1 := one_le_bot b v
  have hHB := (HB2 hr).1
  have hlen : (len b v : ℝ) = (v : ℝ) - u := by
    unfold len; rw [Nat.cast_sub huv.le]
  rw [hlen] at hHB
  have hτR : ((τ - J - 4 : ℕ) : ℝ) = (τ : ℝ) - J - 4 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hτR]
  -- J ≤ b
  have hJb : J ≤ b := by
    have hbase : v - 1 ≤ L (b - 1) := base_le hP
    have hU := L_upper (b - 1)
    have hc : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb]; simp
    rw [hc] at hU
    have h1 : (v : ℝ) - u ≤ L (b - 1) := by
      have : v ≤ L (b - 1) + u := by omega
      have : (v : ℝ) ≤ L (b - 1) + u := by exact_mod_cast this
      linarith
    have : (τ : ℝ) < b + 2 := by
      by_contra hc; push Not at hc; nlinarith
    have : τ < b + 2 := by exact_mod_cast this
    omega
  unfold Lam
  rw [← hbdef, ← hvdef, ← hudef]
  rw [card_filter_prod (Ico (b - J) b) v (fun ρ (y : ℕ) => (u : ℝ) + θ * ((J : ℝ) - ((b - ρ : ℕ) : ℝ)) + 1 ≤ (y : ℝ) ∧
      (y : ℝ) + θ * (((b - ρ : ℕ) : ℝ) - 1) + 1 < v)]
  have hrow : ∀ ρ ∈ Ico (b - J) b, θ * ((τ : ℝ) - J - 4) ≤
      ((((range v).filter (fun (y : ℕ) => (u : ℝ) + θ * ((J : ℝ) - ((b - ρ : ℕ) : ℝ)) + 1 ≤ (y : ℝ) ∧
      (y : ℝ) + θ * (((b - ρ : ℕ) : ℝ) - 1) + 1 < v))).card : ℝ) := by
    intro ρ hρ
    rw [Finset.mem_Ico] at hρ
    have hj1 : 1 ≤ b - ρ := by omega
    have hjJ : b - ρ ≤ J := by omega
    have hjR : (1 : ℝ) ≤ ((b - ρ : ℕ) : ℝ) := by exact_mod_cast hj1
    have hjJR : ((b - ρ : ℕ) : ℝ) ≤ J := by exact_mod_cast hjJ
    have hc := count_ge (N := v) (α := (u : ℝ) + θ * ((J : ℝ) - ((b - ρ : ℕ) : ℝ)) + 1)
      (β := (v : ℝ) - θ * (((b - ρ : ℕ) : ℝ) - 1) - 1)
      (fun (y : ℕ) => (u : ℝ) + θ * ((J : ℝ) - ((b - ρ : ℕ) : ℝ)) + 1 ≤ (y : ℝ) ∧
        (y : ℝ) + θ * (((b - ρ : ℕ) : ℝ) - 1) + 1 < v)
      (by have : (0 : ℝ) ≤ u := Nat.cast_nonneg _; nlinarith) (by nlinarith)
      (fun y h1 h2 => ⟨h1, by linarith⟩)
    nlinarith
  have hsum := Finset.card_nsmul_le_sum (Ico (b - J) b) _ _ hrow
  rw [Nat.card_Ico, show b - (b - J) = J by omega, nsmul_eq_mul] at hsum
  push_cast
  linarith

/-- birth row of the track through the pair `(t, v)`. -/
theorem exists_birth (t v : ℕ) : ∃ b, ∀ t', b ≤ t' → t' ≤ t → run t' v :=
  ⟨t + 1, fun t' h1 h2 => by omega⟩

open Classical in
noncomputable def birth (t v : ℕ) : ℕ := Nat.find (exists_birth t v)

theorem birth_spec {t v : ℕ} (h : run t v) :
    birth t v ≤ t ∧ (∀ t', birth t v ≤ t' → t' ≤ t → run t' v) ∧ 1 ≤ birth t v ∧
      ¬ run (birth t v - 1) v := by
  classical
  have hle : birth t v ≤ t := by
    unfold birth
    exact Nat.find_min' (exists_birth t v) (fun t' h1 h2 => by
      have : t' = t := by omega
      rw [this]; exact h)
  have hsp : ∀ t', birth t v ≤ t' → t' ≤ t → run t' v := by
    unfold birth; exact Nat.find_spec (exists_birth t v)
  have h1 : 1 ≤ birth t v := by
    by_contra h0
    have := hsp 0 (by omega) (by omega)
    exact run_zero v this
  refine ⟨hle, hsp, h1, fun hc => ?_⟩
  have : ∀ t', birth t v - 1 ≤ t' → t' ≤ t → run t' v := by
    intro t' a b
    by_cases ht : t' = birth t v - 1
    · rw [ht]; exact hc
    · exact hsp t' (by omega) b
  have hmin : birth t v ≤ birth t v - 1 := by
    conv_lhs => unfold birth
    exact Nat.find_min' (exists_birth t v) this
  omega

/-- pairs with remaining lifetime ≥ J+5 are at most `Σ_P (τ_P - J - 4)⁺`. -/
theorem count_long (m J : ℕ) :
    ((pairs m).filter (fun p => J + 5 ≤ life p.1 p.2)).card ≤
      ∑ P ∈ tracks m, (life P.1 P.2 - J - 4) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (birth p.1 p.2, p.2)) (t := tracks m)]
  · apply Finset.sum_le_sum
    intro P hP
    calc _ ≤ ((range (life P.1 P.2 - J - 4)).image (fun d => (P.1 + d, P.2))).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
          unfold pairs at hp1
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1
          obtain ⟨_, hr⟩ := hp1
          obtain ⟨hle, hsp, _, _⟩ := birth_spec hr
          rw [Prod.ext_iff] at hp3
          obtain ⟨e1, e2⟩ := hp3
          simp only at e1 e2
          rw [Finset.mem_image]
          refine ⟨p.1 - P.1, ?_, ?_⟩
          · rw [Finset.mem_range]
            have hs := life_shift (t := P.1) (v := P.2) (d := p.1 - P.1) (fun k hk => by
              rw [← e2]; exact hsp _ (by omega) (by omega))
            rw [show P.1 + (p.1 - P.1) = p.1 by omega] at hs
            rw [e2] at hp2
            omega
          · rw [Prod.ext_iff]; simp only; constructor
            · omega
            · exact e2.symm
      _ ≤ _ := Finset.card_image_le.trans (by simp)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨hp1, _⟩ := hp
    unfold pairs at hp1
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1
    obtain ⟨⟨ht, hv⟩, hr⟩ := hp1
    obtain ⟨hle, hsp, _, h0⟩ := birth_spec hr
    simp only [Finset.mem_coe]
    unfold tracks pairs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, hv⟩, hsp _ le_rfl hle⟩, h0⟩

theorem layer (m J : ℕ) (hJ : 1 ≤ J) :
    θ * J * (((pairs m).filter (fun p => J + 5 ≤ life p.1 p.2)).card : ℝ) ≤
      (F m : ℝ) + ∑ p ∈ (pairs m).filter (fun p => life p.1 p.2 < J), (len p.1 p.2 : ℝ) := by
  classical
  have hθ := θ_bounds
  have hθJ : 0 ≤ θ * J := mul_nonneg (by linarith [hθ.1]) (Nat.cast_nonneg _)
  have h1 : (((pairs m).filter (fun p => J + 5 ≤ life p.1 p.2)).card : ℝ) ≤
      ∑ P ∈ tracks m, ((life P.1 P.2 - J - 4 : ℕ) : ℝ) := by
    exact_mod_cast count_long m J
  have h2 : ∑ P ∈ tracks m, θ * J * ((life P.1 P.2 - J - 4 : ℕ) : ℝ) ≤
      ∑ P ∈ tracks m, ((Lam J P).card : ℝ) :=
    Finset.sum_le_sum (fun P hP => Lam_card hP)
  have h3 : ((tracks m).biUnion (Lam J)).card = ∑ P ∈ tracks m, (Lam J P).card :=
    Finset.card_biUnion Lam_disj
  have h4 : ((tracks m).biUnion (Lam J)).card ≤ (shortSet J m).card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr (fun P hP => Lam_sub hP))
  have h5 := card_shortSet J m
  have h34 : ∑ P ∈ tracks m, ((Lam J P).card : ℝ) ≤ ((shortSet J m).card : ℝ) := by
    rw [h3] at h4; exact_mod_cast h4
  calc θ * J * (((pairs m).filter (fun p => J + 5 ≤ life p.1 p.2)).card : ℝ)
      ≤ θ * J * ∑ P ∈ tracks m, ((life P.1 P.2 - J - 4 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hθJ
    _ = ∑ P ∈ tracks m, θ * J * ((life P.1 P.2 - J - 4 : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := h2.trans (h34.trans h5)

end X2x3
