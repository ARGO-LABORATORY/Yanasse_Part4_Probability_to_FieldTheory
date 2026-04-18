/-
  Yanasse B_reprove: item_id=33, schema_id=135 (all_goals, arity=1)
  Source: MB_PRO_6966 (memLp) — uses `all_goals fun_prop` to dispatch measurability goals
  Target: MB_FIE_3273 (sq_add_sq) — existential over ZMod p

  Semantic adaptation:
    Source pattern: `all_goals fun_prop` batches measurability side-conditions.
    Target pattern: `all_goals (decide +revert)` batches decidable arithmetic
    goals after `fin_cases` reduces to concrete Fin 2 values.

  Both patterns share the same structural role: after a branching tactic
  (rewrite side-conditions / fin_cases enumeration), a single `all_goals`
  call dispatches all remaining goals through domain-specific automation.

  Status: CLOSED — full proof compiles.
-/
import Mathlib.FieldTheory.Finite.Basic

open Polynomial FiniteField

-- MAIN RESULT: uses `all_goals (decide +revert)` to batch-close the p=2 branch
set_option backward.isDefEq.respectTransparency false in
theorem sq_add_sq_reproof (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = x := by
  rcases hp.1.eq_two_or_odd with rfl | hp_odd
  · -- p = 2 case: enumerate all values and batch-decide
    change Fin 2 at x
    fin_cases x <;> dsimp
    -- Two goals remain: ∃ a b : ZMod 2, a^2 + b^2 = 0 and ...= 1
    -- `all_goals (decide +revert)` dispatches both — the transferred schema
    all_goals (decide +revert)
  -- p odd case: polynomial counting argument (unchanged from original)
  let f : (ZMod p)[X] := X ^ 2
  let g : (ZMod p)[X] := X ^ 2 - C x
  obtain ⟨a, b, hab⟩ : ∃ a b, f.eval a + g.eval b = 0 :=
    @exists_root_sum_quadratic _ _ _ _ f g (degree_X_pow 2) (degree_X_pow_sub_C (by decide) _)
      (by rw [ZMod.card, hp_odd])
  refine ⟨a, b, ?_⟩
  rw [← sub_eq_zero]
  simpa only [f, g, eval_C, eval_X, eval_pow, eval_sub, ← add_sub_assoc] using hab
