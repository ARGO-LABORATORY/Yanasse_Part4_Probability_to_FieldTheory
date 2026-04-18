import Mathlib.FieldTheory.Finite.Basic

/-!
## Yanasse item 36: measurability → sq_add_sq

Transfer schema 253 (measurability, arity=0) from Mathlib.Probability to Mathlib.FieldTheory.
Semantic adaptation: measurability → decide (both zero-arg domain-complete automation).

Source: tendsto_densityProcess_atTop_empty_of_antitone uses `measurability` to close
NullMeasurableSet side conditions by recursively applying @[measurability]-tagged lemmas.

Target: sq_add_sq proves that every element of ZMod p is a sum of two squares.
The p=2 branch is decidable and can be closed by `decide` (after reverting free variables),
replacing the original 4-line manual proof (change/fin_cases/use/simp).
-/

open FiniteField Polynomial in
set_option backward.isDefEq.respectTransparency false in
theorem ZMod.sq_add_sq_reproof (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = x := by
  rcases hp.1.eq_two_or_odd with rfl | hp_odd
  · -- p = 2: zero-arg automation (semantic analog of measurability)
    -- decide enumerates ZMod 2 and verifies all cases automatically
    revert x hp; decide
  · -- p odd: polynomial counting argument (Chevalley–Warning style, unchanged)
    let f : (ZMod p)[X] := X ^ 2
    let g : (ZMod p)[X] := X ^ 2 - C x
    obtain ⟨a, b, hab⟩ : ∃ a b, f.eval a + g.eval b = 0 :=
      @exists_root_sum_quadratic _ _ _ _ f g (degree_X_pow 2) (degree_X_pow_sub_C (by decide) _)
        (by rw [ZMod.card, hp_odd])
    refine ⟨a, b, ?_⟩
    rw [← sub_eq_zero]
    simpa only [f, g, eval_C, eval_X, eval_pow, eval_sub, ← add_sub_assoc] using hab
