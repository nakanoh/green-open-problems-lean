module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Density
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Green 50 for nonempty downsets

The two holes below are the statements for Palomar to compare with Solution.
The downset predicate is specified in full in both modules.
-/

@[expose] public section

set_option autoImplicit false
open scoped Pointwise

namespace Green50

/-- Hereditary with respect to containment of the sets of nonzero coordinates. -/
def IsDownset {n : ℕ} (A : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ A, ∀ y : Fin n → ZMod 2, (∀ i, y i ≠ 0 → x i ≠ 0) → y ∈ A

/-- For a nonempty downset, three summands already contain a subspace with
codimension at most (3/2) log₂(1/α). -/
theorem green_50.variants.downset_three :
    ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 2),
    A.Nonempty → IsDownset A →
    let α : ℝ := A.dens
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      (W : Set (Fin n → ZMod 2)) ⊆ ↑(3 • A) ∧
      (n : ℝ) - (3 / 2 : ℝ) * Real.logb 2 (1 / α) ≤ Module.finrank (ZMod 2) W := by
  sorry

/-- Green's Problem 50 restricted to nonempty downsets, in the quantifier order
of the original conjecture. The witnesses are C = 3/2 and v = 0. -/
theorem green_50.variants.downset :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 2),
    A.Nonempty → IsDownset A →
    let α : ℝ := A.dens
    ∃ (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
      v +ᵥ (W : Set (Fin n → ZMod 2)) ⊆ ↑(10 • A) ∧
      (n : ℝ) - C * Real.logb 2 (1 / α) ≤ Module.finrank (ZMod 2) W := by
  sorry

end Green50
