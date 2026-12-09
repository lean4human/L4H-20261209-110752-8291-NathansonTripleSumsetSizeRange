import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.Nat.Choose.Basic

open scoped Pointwise

universe u

/-- The exact size range for ordinary triple sumsets in an ordered abelian group. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (k t : ℕ), 6 ≤ k →
      ((∃ A : Finset G, A.card = k ∧ ((A + A) + A).card = t) ↔
        (Nontrivial G ∧ (t = 3 * k - 2 ∨ (3 * k ≤ t ∧ t ≤ (k + 2).choose 3))))
