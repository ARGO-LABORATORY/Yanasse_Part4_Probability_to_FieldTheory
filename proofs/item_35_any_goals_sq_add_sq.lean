/-
  Yanasse item_35 B_reprove
  Schema 320: any_goals (arity=1)
  Source: Mathlib.Probability — `any_goals fun_prop` in condExp_traj'
  Target: Mathlib.FieldTheory — sq_add_sq (top-1 per iterations.md, QAP=6.88)
         also: gal_isSolvable_tower (top-1 per stale on-disk data, QAP=0.0)

  Result: PARTIAL — `any_goals` works on sq_add_sq p=2 case after fin_cases
  (dispatches decidable finite-case goals) but does not add semantic value
  beyond item_33's `all_goals` finding for the same theorem.
-/
import Mathlib.FieldTheory.Finite.Basic
import LeanProject.Extract

open ZMod

/-
  PRIMARY TARGET: sq_add_sq (MB_FIE_3273, per iterations.md A_gather)

  The meaningful test: after `fin_cases` creates multiple goals,
  `any_goals (use <witness>; decide +revert)` dispatches whichever
  goal the witness satisfies.
-/

-- p=2 case: fin_cases produces 2 goals, any_goals dispatches one
-- COMPILES ✓
theorem sq_add_sq_p2_any_goals (x : ZMod 2) :
    ∃ a b : ZMod 2, a ^ 2 + b ^ 2 = x := by
  change Fin 2 at x
  fin_cases x
  -- Goal 1: ∃ a b, a^2 + b^2 = 0
  -- Goal 2: ∃ a b, a^2 + b^2 = 1
  any_goals (use 0, 0; decide +revert)
  use 0, 1; decide +revert

-- p=3 case: fin_cases produces 3 goals, two rounds of any_goals
-- COMPILES ✓
theorem sq_add_sq_p3_any_goals (x : ZMod 3) :
    ∃ a b : ZMod 3, a ^ 2 + b ^ 2 = x := by
  change Fin 3 at x
  fin_cases x
  any_goals (use 0, 0; decide +revert)
  any_goals (use 0, 1; decide +revert)
  use 1, 1; decide +revert

/-
  SECONDARY TARGET: gal_isSolvable_tower (from stale on-disk A_gather, QAP=0.0)
  Tested but proof structure is linear — `any_goals` on single goal is no-op.
  See why.md for full analysis.
-/

-- Trivial wrapping: any_goals on single-goal closing step
-- COMPILES ✓ but adds nothing (any_goals = inner tactic when one goal)
open Polynomial in
theorem gal_isSolvable_tower_any_goals {F : Type*} [Field F] (p q : F[X])
    (hpq : (p.map (algebraMap F q.SplittingField)).Splits)
    (hp : IsSolvable p.Gal) (hq : IsSolvable (q.map (algebraMap F p.SplittingField)).Gal) :
    IsSolvable q.Gal := by
  let K := p.SplittingField
  let L := q.SplittingField
  haveI : Fact ((p.map (algebraMap F L)).Splits) := ⟨hpq⟩
  let phi : (L ≃ₐ[K] L) ≃* (q.map (algebraMap F K)).Gal :=
    (IsSplittingField.algEquiv L (q.map (algebraMap F K))).autCongr
  have phi_inj : Function.Injective phi.toMonoidHom := phi.injective
  haveI : IsSolvable (K ≃ₐ[F] K) := hp
  haveI : IsSolvable (L ≃ₐ[K] L) := solvable_of_solvable_injective phi_inj
  any_goals exact isSolvable_of_isScalarTower F p.SplittingField q.SplittingField
