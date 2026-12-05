import Mathlib

/-!
# The N^{3/2} bound for binary digit changes of powers of 3 — statement only

`changes x` counts the positions `i` (from `0` up to the length of `x`) where the binary digit
`x_i` differs from `x_{i-1}`, with the convention `x_{-1} = 0` (and digits above the top are `0`).

For `x = 3^n` this is `f_n` = (changes inside the binary string of `3^n`) + 2: the two ends
(the units digit `1` against the imagined `0` below, and the leading `1` against the zeros above)
are counted. Example: `243 = 11110011₂` has 2 interior changes, so `changes 243 = 4`.
-/

/-- Number of binary digit changes of `x`, counting both ends:
write the binary digits of `x` (units digit first), put a `0` at each end,
and count the adjacent pairs that differ. -/
def changes (x : ℕ) : ℕ :=
  let d := [0] ++ Nat.digits 2 x ++ [0]
  ((d.zip d.tail).filter (fun p => p.1 ≠ p.2)).length

-- sanity checks, verified by Lean:
example : Nat.digits 2 243 = [1, 1, 0, 0, 1, 1, 1, 1] := by norm_num  -- 243 = 11110011₂, units first
example : changes 243 = 4 := by decide   -- 2 interior changes + 2 ends
example : changes 1 = 2 := by decide     -- 3^0 = 1₂: just the two ends
example : changes 9 = 4 := by decide     -- 3^2 = 1001₂: 2 interior + 2 ends
example : changes 81 = 6 := by decide    -- 3^4 = 1010001₂: 4 interior + 2 ends

/-- `F m = ∑_{n<m} changes (3^n)`. -/
def F (m : ℕ) : ℕ := ∑ n ∈ Finset.range m, changes (3 ^ n)

/-- The main claim: `∑_{n<m} changes (3^n) ≥ m^{3/2} / 35` for every `m ≥ 1`.
It is proved as `F_ge` in `X2x3/Main.lean`. -/
def Claim : Prop := ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ ((3 : ℝ) / 2) / 35 ≤ (F m : ℝ)
