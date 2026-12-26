import ClassicalFPP.RealInfinitesimalCharacter

/-! The statement of Theorem 2.4. No assertion of this proposition is made here. -/

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.HarishChandraAction

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} (X : HarishChandraAction P V)

/-- Hermiticity means existence of a nondegenerate invariant Hermitian form. -/
def IsHermitian : Prop :=
  ∃ H : X.InvariantHermitianForm, H.Nondegenerate

/-- An isomorphism with the Cartan twist is a complex linear automorphism
commuting with the compact coaction and intertwining the real Lie action
with its composition with the given Cartan involution. -/
def IsIsomorphicToCartanTwist : Prop :=
  ∃ T : V ≃ₗ[ℂ] V,
    X.compactAction.coact.comp T.toLinearMap =
      (T.toLinearMap.rTensor (ℂ ⊗[ℝ] A₀)).comp X.compactAction.coact ∧
    ∀ (Y : g₀) (v : V),
      T (X.lieAction (1 ⊗ₜ[ℝ] Y) v) =
        X.lieAction (1 ⊗ₜ[ℝ] P.theta Y) (T v)

/-- The statement of Theorem 2.4, with the real infinitesimal character
defined by the action of the center of the enveloping algebra.
Reference: Davis--Mason-Brown, Lemma 2.4, arXiv:2411.01372. -/
def HermitianCriterionStatement (P : CartanPair A₀ g₀) : Prop :=
  ∀ (W : Type*) [AddCommGroup W] [Module ℂ W]
    (M : HarishChandraAction P W) (C : PositiveCartan (ℂ ⊗[ℝ] g₀)),
    M.IsIrreducible → C.HasRealInfinitesimalCharacter M.lieAction →
      (M.IsIsomorphicToCartanTwist ↔ M.IsHermitian)

end ClassicalFPP.HarishChandraAction
