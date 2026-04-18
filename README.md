# Yanasse Part 4: Probability Theory &rarr; Field Theory

New Lean 4 proofs of the sum-of-two-squares theorem in finite fields, discovered by transferring tactic invocation patterns from Probability Theory via GPU-accelerated relational analogy matching.

> **Method.** GPU-accelerated NP-hard relational analogy (Deep Vision, running on a MacBook Air via Apple MPS) identifies structurally similar proof states across 217,133 Mathlib-extracted entries; an AI reasoning agent semantically adapts the source tactic pattern to the target theorem. The matching engine is entirely domain-independent.

## Repository contents

| File | Description |
|------|-------------|
| `yanasse_part4.tex` | Paper (LaTeX source) |
| `yanasse_part4.pdf` | Compiled paper |
| `proofs/item_33_all_goals_sq_add_sq.lean` | New proof: `all_goals` schema &rarr; `all_goals (decide +revert)` batches finite-type goals |
| `proofs/item_35_any_goals_sq_add_sq.lean` | New proof: `any_goals` schema &rarr; `any_goals (use 0,0; decide +revert)` partial dispatch |
| `proofs/item_36_measurability_sq_add_sq.lean` | New proof: `measurability` schema &rarr; `revert x hp; decide` (semantic: zero-arg automation) |
| `proofs/item_37_by_cases_sq_add_sq.lean` | New proof: `by_cases` schema &rarr; `by_cases hp2 : p = 2` (full reproof, proof-architecture transfer) |

## Results

4 new Lean-verified proofs from 4 successful schema transfers out of 10 attempts (40% schema success rate). Zero `sorry` declarations. All proofs target the same theorem --- the **target attractor** phenomenon:

- **`ZMod.sq_add_sq`** (FieldTheory.Finite.Basic): for every prime `p` and every `x : ZMod p`, there exist `a, b : ZMod p` with `a² + b² = x`.

| Item | Source schema | Target theorem | Adaptation |
|------|--------------|----------------|------------|
| 33 | `all_goals fun_prop` | `sq_add_sq` | `all_goals (decide +revert)` batch-closes decidable goals after `fin_cases`; first successful `all_goals` transfer in the series |
| 35 | `any_goals fun_prop` | `sq_add_sq` | `any_goals (use 0,0; decide +revert)` partial dispatch; overlaps item 33 |
| 36 | `measurability` | `sq_add_sq` | `revert x hp; decide` replaces 4-line manual proof; semantic analog (zero-arg domain-complete automation) |
| 37 | `by_cases hκ : IsSFiniteKernel κ` | `sq_add_sq` | `by_cases hp2 : p = 2` restructures entire proof; regularity-guard &rarr; characteristic-boundary transfer |

## Key findings

1. **Target attractor.** All 10 schemas match the same target theorem (`sq_add_sq`), with QAP scores 6.37--12.25. The proof state's compact entity set (3 entities) permits high-quality many-to-one matchings from larger probability proof states. This is the first pair where all schemas converge on a single target.

2. **Convergence to `decide`.** Three independent schemas (`all_goals`, `any_goals`, `measurability`) all transfer via the same target mechanism --- `decide` for finite-type automation --- despite originating from completely different source patterns (measurability batch-closing, heterogeneous subgoal dispatch, zero-argument domain-complete automation).

3. **Proof-architecture transfer.** Item 37 (`by_cases`) is the deepest: it restructures the entire proof from `rcases`-on-disjunction to `by_cases`-on-condition, transferring the probability-theory "regularity guard" idiom (split on `IsSFiniteKernel`) to field theory's "characteristic boundary" pattern (split on `p = 2`).

4. **Cross-pair confirmation.** `by_cases` is now the most consistently transferable architecture-level schema (2/4 full successes across the series). Type-gated schemas (`lift`, `congrm`) maintain 0/4 across all target areas.

## Building

Requires Lean 4 (v4.29.0+) and Mathlib (v4.29.0+). Each proof file is self-contained:

```lean
import Mathlib
```

## Citation

```bibtex
@article{linhares2026yanasse4,
  title   = {Yanasse: Finding New Proofs from Deep Vision's Analogies --- Part~4:
             Probability Theory to Field Theory},
  author  = {Linhares, Alexandre},
  year    = {2026},
  month   = {April},
  publication = {Argolab.org Report for Dissemination}
}
```

## Authors

- **Alexandre Linhares** (alexandre@linhares.ltd)

## License

MIT. See [LICENSE](LICENSE).
