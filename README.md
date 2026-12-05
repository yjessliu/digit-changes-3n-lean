# Binary digit changes of powers of 3: a Lean proof of F(N) ≥ N^{3/2}/35

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24875375.svg)](https://doi.org/10.5281/zenodo.24875375)

This repository contains a complete Lean 4 + Mathlib proof of the following theorem.

**Theorem.** For an integer x ≥ 1, let `changes x` be the number of places where adjacent binary digits of x differ, after
putting a 0 at each end of the binary string. (For odd x this is the number of digit changes inside the string, plus 2.)
Let F(m) = Σ_{n<m} changes(3^n). Then for every m ≥ 1,

    F(m) ≥ m^{3/2} / 35.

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

## Use of generative AI

The proof was found by AI agents (Anthropic Claude models, run in Claude Code) directed by the author, on 1 December 2026.
It was checked by an independent AI referee pass (which found a needed fix, later confirmed by the formalization), and this Lean formalization was written by an AI agent on
5 December 2026. Literature searches were also AI-run. The author directed the research and is responsible for the
content; trust in the theorem rests on the Lean check above, which anyone can rerun.

## Author

Jess Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
