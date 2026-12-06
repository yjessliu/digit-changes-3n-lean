import Mathlib
import X2x3.Statement

/-!
# abc ⇒ bounds on runs and digit changes of `3^n` — statements only (CLAIM ABC-1)

Nothing here is assumed as an axiom. The abc conjecture enters only as a *hypothesis*
`ABCBound f` (a `Prop`) in the statements below; the proofs are in `X2x3/ABC.lean` and `X2x3/ABCD.lean`.

* `rad n` : the product of the distinct primes dividing `n` (`rad 0 = 1` by convention of the formula).
* `ABCBound f` : "for every coprime `a + b = c` with `a, b > 0`, `c ≤ f (rad (a b c))`".
  Standard abc with exponent `1 + η` is `ABCBound (fun R => K * R ^ (1 + η))`.
* `longestRun x` : the length of the longest block of equal consecutive binary digits of `x`.

Main statements (proofs: `X2x3/ABC.lean` for A–C, `X2x3/ABCD.lean` for D):
* `ABC_A`   (parametric) : `ABCBound f`, `f` monotone on `[1, ∞)` ⇒ for every `n` there is `e ≤ n` with
  `3^n / 3^e ≤ f (12 · 3^n / (2^ℓ · 9^e))`, where `ℓ = longestRun (3^n)` and `3^e` is the gcd of the abc triple.
* `ABC_B`   (exponent `1 + η`) : `ℓ ≤ η/(1+η) · n · log₂3 + log₂12 + log₂K/(1+η)`.
* `Runs_C`  (unconditional) : for odd `x`, `#bits(x) ≤ longestRun x · (changes x - 1)` (`changes x - 1` = number of runs).
* `ABC_C`   (combination) : under `ABCBound (K R^{1+η})`, a lower bound for `changes (3^n)` and for `F m`.
* `ABC_D_run`, `ABC_D_F` (RST form `rstF κ C₀`) : `ℓ_n ≤ C √(n / log n)` and `F m ≥ c m^{3/2} √(log m)` for large `n`, `m`.
-/

/-- Radical: product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

-- sanity checks, verified by Lean:
example : rad 12 = 6 := by
  rw [rad, show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.prime_three.primeFactors]; decide
example : rad 1 = 1 := by simp [rad]
example : rad 72 = 6 := by
  rw [rad, show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]; decide

/-- The abc inequality with error function `f`, as a hypothesis (NOT an axiom):
every coprime triple `a + b = c` of positive integers has `c ≤ f (rad (a b c))`. -/
def ABCBound (f : ℝ → ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → (c : ℝ) ≤ f (rad (a * b * c))

/-- `x` has a block of `ℓ` equal binary digits starting at position `j`
(positions counted from the units digit, which is position `0`). -/
def HasRun (x j ℓ : ℕ) : Prop :=
  j + ℓ ≤ (Nat.digits 2 x).length ∧
    ∀ i < ℓ, (Nat.digits 2 x).getD (j + i) 0 = (Nat.digits 2 x).getD j 0

instance (x j ℓ : ℕ) : Decidable (HasRun x j ℓ) := by unfold HasRun; infer_instance

/-- Length of the longest block of equal consecutive binary digits of `x` (`0` for `x = 0`). -/
def longestRun (x : ℕ) : ℕ :=
  ((Finset.range ((Nat.digits 2 x).length + 1)).filter
    (fun ℓ => ∃ j < (Nat.digits 2 x).length + 1, HasRun x j ℓ)).sup id

-- sanity checks, verified by Lean:
example : longestRun 243 = 4 := by decide    -- 3^5 = 11110011₂
example : longestRun 2187 = 3 := by decide   -- 3^7 = 100010001011₂
example : longestRun 1 = 1 := by decide
example : longestRun 0 = 0 := by decide
example : changes 2 = 2 := by decide       -- 10₂: even x, 2 runs, changes = 2 (hence `Runs_C` needs x odd)

/-- (A) parametric: abc with a monotone error function `f` bounds the longest run of `3^n`.
`3^e` is the gcd of the abc triple built from the longest run. -/
def ABC_A : Prop :=
  ∀ f : ℝ → ℝ, ABCBound f → MonotoneOn f (Set.Ici 1) → ∀ n : ℕ,
    ∃ e ≤ n, (3 : ℝ) ^ n / 3 ^ e ≤ f (12 * 3 ^ n / (2 ^ longestRun (3 ^ n) * 9 ^ e))

/-- (B) abc with exponent `1 + η` and constant `K`:
`longestRun (3^n) ≤ η/(1+η) · n · log₂3 + log₂12 + log₂K/(1+η)` for every `n`. -/
def ABC_B : Prop :=
  ∀ K η : ℝ, 0 < K → 0 ≤ η → ABCBound (fun R => K * R ^ (1 + η)) → ∀ n : ℕ,
    (longestRun (3 ^ n) : ℝ) ≤
      η / (1 + η) * n * Real.logb 2 3 + Real.logb 2 12 + Real.logb 2 K / (1 + η)

/-- (C, unconditional) for ODD `x` the number of runs of binary digits is `changes x - 1`
(for even `x` the padding zero below merges with the lowest run, so this would be off by one),
and each run has length `≤ longestRun x`, so `#bits(x) ≤ longestRun x · (changes x - 1)`. -/
def Runs_C : Prop :=
  ∀ x : ℕ, x % 2 = 1 → (Nat.digits 2 x).length ≤ longestRun x * (changes x - 1)

/-- (C, conditional) under abc with exponent `1 + η`, writing
`β n = η/(1+η) · n · log₂3 + log₂12 + log₂K/(1+η)`:
`n · log₂3 < β n · (changes (3^n) - 1)` for every `n`, and `∑_{n<m} (1 + n log₂3 / β n) ≤ F m`. -/
def ABC_C : Prop :=
  ∀ K η : ℝ, 0 < K → 0 ≤ η → ABCBound (fun R => K * R ^ (1 + η)) →
    let β : ℕ → ℝ := fun n =>
      η / (1 + η) * n * Real.logb 2 3 + Real.logb 2 12 + Real.logb 2 K / (1 + η)
    (∀ n : ℕ, (n : ℝ) * Real.logb 2 3 < β n * ((changes (3 ^ n) : ℝ) - 1)) ∧
    (∀ m : ℕ, ∑ n ∈ Finset.range m, (1 + n * Real.logb 2 3 / β n) ≤ (F m : ℝ))

/-! ## (D) Robert–Stewart–Tenenbaum form (addendum) -/

/-- RST-type abc error function: `max C₀ (R · exp(κ · √(log R* / log log R*)))` with `R* = max R 16`.
Capping below at `16` (> e^e ≈ 15.15, where `log t / log log t` starts increasing) and the `max C₀`
absorb all small radicals; for `R ≥ 16` and `R · exp(…) ≥ C₀` this is exactly `R · exp(κ √(log R / log log R))`. -/
noncomputable def rstF (κ C₀ : ℝ) (R : ℝ) : ℝ :=
  max C₀ (R * Real.exp (κ * Real.sqrt (Real.log (max R 16) / Real.log (Real.log (max R 16)))))

/-- (D, runs) RST-form abc ⇒ `longestRun (3^n) ≤ C · √(n / log n)` for all large `n`,
with the explicit constant `C = (log 12 + 2κ) / log 2`. -/
def ABC_D_run : Prop :=
  ∀ κ C₀ : ℝ, 0 ≤ κ → ABCBound (rstF κ C₀) → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (longestRun (3 ^ n) : ℝ) ≤ (Real.log 12 + 2 * κ) / Real.log 2 * Real.sqrt (n / Real.log n)

/-- (D, sums) RST-form abc ⇒ `F m ≥ c · m^{3/2} · √(log m)` for all large `m`, for some `c > 0`. -/
def ABC_D_F : Prop :=
  ∀ κ C₀ : ℝ, 0 ≤ κ → ABCBound (rstF κ C₀) → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    c * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log m) ≤ (F m : ℝ)
