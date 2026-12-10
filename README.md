# Binary digit changes of powers of 3: a Lean proof of F(N) ≥ N^{3/2}/35

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24875375.svg)](https://doi.org/10.5281/zenodo.24875375)

This repository contains a complete Lean 4 + Mathlib proof of the following theorem.

**Note.** The accompanying note, with the informal proof, examples and literature, is aiXiv:2612.03224 (https://aixiv.online/abs/2612.03224).

**Theorem.** For an integer x ≥ 1, let `changes x` be the number of places where adjacent binary digits of x differ, after
putting a 0 at each end of the binary string. (For odd x this is the number of digit changes inside the string, plus 2.)
Let F(m) = Σ_{n<m} changes(3^n). Then for every m ≥ 1,

    F(m) ≥ m^{3/2} / 35.

The two padded ends matter for small m. Every power of 3 is odd, so the two end zeros add 2 to each `changes(3^n)`, and
F(m) ≥ 2m holds for that reason alone. For m ≤ 4900 the proof uses only this (`small_case`); the bound m^{3/2}/35 beats
2m only for m > 4900. If one counted only the changes inside the binary string, the stated bound would fail for small m
(for m = 1 the count is 0). The growth rate m^{3/2} is not affected, since F(m) − 2m ≥ m^{3/2}/35 − 2m.

Since the first m powers of 3 have about (log₂3/2)·m² binary digits in total, the conjecture is that F(m) grows like m².
The best bound we found in print is F(m) ≫ m (log m)^{3/2−ε} (M. Fuchs, J. Théor. Nombres Bordeaux 14 (2002)).

## The statement

Everything the theorem depends on is in [`X2x3/Statement.lean`](X2x3/Statement.lean). It is short and readable:

```lean
def changes (x : ℕ) : ℕ :=
  let d := [0] ++ Nat.digits 2 x ++ [0]
  ((d.zip d.tail).filter (fun p => p.1 ≠ p.2)).length

def F (m : ℕ) : ℕ := ∑ n ∈ Finset.range m, changes (3 ^ n)

def Claim : Prop := ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ ((3 : ℝ) / 2) / 35 ≤ (F m : ℝ)
```

The proof is `theorem F_ge : Claim` at the end of [`X2x3/Main.lean`](X2x3/Main.lean).

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
```

The build prints

    'F_ge' depends on axioms: [propext, Classical.choice, Quot.sound]

i.e. only Lean's three standard axioms: no `sorry`, no `native_decide`, no added axioms.

## Structure of the proof

| File | Content |
|---|---|
| `Bits.lean` | digit changes as residues: a run of equal digits just below height v in x means x ≡ 2^v + s (mod 2^{v+1}) with s small |
| `Runs.lean` | multiplying by 3 sends s to 3s, so a run keeps its top and shrinks by about log₂3 digits per row; bounds 1.584 ≤ log₂3 ≤ 1.585 |
| `Layer.lean` | the lifetime layer lemma: counting runs by their remaining lifetime |
| `Algebra.lean` | the counting recursion and the square-root telescoping |
| `Main.lean` | small m (F(m) ≥ 2m), large m (explicit constants), and the main theorem |

## Conditional results under the abc conjecture (added in v1.1)

`X2x3/ABCStatement.lean`, `X2x3/ABC.lean`, `X2x3/ABCD.lean` prove what the abc conjecture would give for the same problem.
**abc is never assumed as an axiom.** It appears only as the hypothesis

```lean
def ABCBound (f : ℝ → ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → (c : ℝ) ≤ f (rad (a * b * c))
```

with `rad n` the product of the distinct primes dividing `n`, and `longestRun x` the longest block of equal binary digits of `x`.

| Lean name | Statement (informal) |
|---|---|
| `abc_A` | if `ABCBound f` with `f` increasing on `[1, ∞)`, then for every `n` there is `e ≤ n` with `3^n/3^e ≤ f(12·3^n/(2^ℓ·9^e))`, `ℓ = longestRun(3^n)` |
| `abc_B` | abc with exponent `1+η` (`f(R) = K·R^(1+η)`): `longestRun(3^n) ≤ η/(1+η)·n·log₂3 + log₂12 + log₂K/(1+η)` |
| `runs_C` | (unconditional) for odd `x`: `#bits(x) ≤ longestRun(x)·(changes x − 1)` |
| `abc_C` | under `abc_B`'s hypothesis: lower bounds for `changes(3^n)` and for `F m` |
| `abc_D_run` | Robert–Stewart–Tenenbaum form `f(R) = max(C₀, R·exp(κ√(log R*/log log R*)))`, `R* = max(R,16)`: `longestRun(3^n) ≤ C·√(n/log n)` for large `n` |
| `abc_D_F` | same hypothesis: `F m ≥ c·m^{3/2}·√(log m)` for large `m` |

For comparison, the unconditional theorem above gives `F m ≥ m^{3/2}/35`: under the strongest explicit form of abc the bound
improves only by a factor `√(log m)`, and fixed-exponent abc gives much less. (In the RST form, the `max` with `C₀` covers the
finitely many triples of small radical; that finiteness is the S-unit theorem and is not part of the Lean statement.)

`lake env lean AxiomsABC.lean` prints `[propext, Classical.choice, Quot.sound]` for each of these.

## Use of generative AI

The proof was found by AI agents (Anthropic Claude models, run in Claude Code) directed by the author, on 1 December 2026.
It was checked by an independent AI referee pass (which found a needed fix, later confirmed by the formalization), and this Lean formalization was written by an AI agent on
5 December 2026. Literature searches were also AI-run. The author directed the research and is responsible for the
content; trust in the theorem rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
