/-
  Yanasse item 37, B_reprove: sq_add_sq via by_cases
  Transfer: by_cases from Mathlib.Probability → Mathlib.FieldTheory

  Source pattern: by_cases hκ : IsSFiniteKernel κ
    (splits on regularity condition; negative case is trivial/degenerate)

  Target adaptation: by_cases hp2 : p = 2
    (splits on boundary condition; p=2 case is exhaustive, p≠2 allows polynomial argument)
-/
import Mathlib.FieldTheory.Finite.Basic

open Polynomial FiniteField

namespace Yanasse37

set_option backward.isDefEq.respectTransparency false in
theorem sq_add_sq_by_cases (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = x := by
  -- Semantic adaptation of by_cases from Probability's compProd_add_left:
  -- Source: by_cases hκ : IsSFiniteKernel κ
  --   ¬IsSFiniteKernel → operations degenerate, dispatched by simp
  --   IsSFiniteKernel → real proof via rewriting
  -- Target: by_cases hp2 : p = 2
  --   p = 2 → field is Fin 2, dispatched by exhaustive case analysis
  --   p ≠ 2 → p is odd prime, enabling the polynomial pigeonhole argument
  by_cases hp2 : p = 2
  · -- Degenerate/boundary case: p = 2, ZMod 2 = Fin 2, only two elements
    subst hp2
    change Fin 2 at x
    fin_cases x
    · use 0; simp
    · use 0, 1; simp
  · -- Main case: p ≠ 2, so p is an odd prime
    have hp_odd : p % 2 = 1 := hp.1.mod_two_eq_one_iff_ne_two.mpr hp2
    let f : (ZMod p)[X] := X ^ 2
    let g : (ZMod p)[X] := X ^ 2 - C x
    obtain ⟨a, b, hab⟩ : ∃ a b, f.eval a + g.eval b = 0 :=
      @exists_root_sum_quadratic _ _ _ _ f g (degree_X_pow 2) (degree_X_pow_sub_C (by decide) _)
        (by rw [ZMod.card, hp_odd])
    refine ⟨a, b, ?_⟩
    rw [← sub_eq_zero]
    simpa only [f, g, eval_C, eval_X, eval_pow, eval_sub, ← add_sub_assoc] using hab

end Yanasse37
