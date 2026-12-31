import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTemperedOrientation
import AlgebraicFPP.PlaneParitySimple
import AlgebraicFPP.PlaneCartanCover

/-! Positive general linear blocks in the presence of a residual factor.
The point family can be a product of orthogonal groups. -/

noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g V : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {χ : K →* ℤˣ} {r : K} {π : g →ₗ⁅ℂ⁆ End ℂ V}

open RationalComodule
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (X : Representations.{0} P)

include hk in
theorem ParityTensor.Full.of_pair (hi : X.IsIrreducible) (ha : X.IsHarishChandra)
    (R : Reflection χ r)
    (T : Orientation χ ((pointRepresentation X.coaction).comp κ))
    (comm : ∀ Y v, T.op (X.action Y v) = X.action Y (T.op v)) :
    ParityTensor.Full T X.action := by
  refine ⟨joint_irreducible κ hk X hi,joint_scalar κ hk X hi ha,comm,r,R,?_⟩
  let σ : Representation ℂ K X.V := (pointRepresentation X.coaction).comp κ
  intro Y
  refine ⟨atPoint (κ r).ofConv P.adjoint Y, fun v ↦ ?_⟩
  have h : σ r (X.action Y (σ r v)) =
      X.action (atPoint (κ r).ofConv P.adjoint Y) (σ r (σ r v)) :=
    X.atPoint_action (κ r).ofConv Y (σ r v)
  rw [R.twice] at h
  have he := congrArg (σ r) h
  rw [R.twice] at he
  exact he

end ClassicalFPP.SectionSeven
end

noncomputable section
open CategoryTheory Module Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Topology Classical
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneCartan
open Representations RationalComodule OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι δ : Type} [Group K] [Fintype ι]
  {A g B m : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {Q : GKCoordinates (ℂ ⊗[ℝ] A) g} [Q.Presentation]
  {M : GKCoordinates B m} [M.Presentation]
  (N : NormalizedData Q M) (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (D : (ι → ℤ) → Representations.{0} M) (blocks : ι → δ)
  (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)

variable (X₀ : Representations.{0} Q) (e₀ : X₀ ≅ (N.functor hQ).obj (D (angular l)))
local notation "KX" => ((pointRepresentation (X₀).coaction).comp κ)

variable (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (classification : ∀ d, DiscreteParameter blocks d →
      QuotientAndLowest ((N.functor hQ).obj (D d)))
    (finite : FiniteDimensional ℂ ((N.functor hQ).obj (D (angular l)) ⟶ (N.functor hQ).obj (D (angular l))))
    (splitOff : ∀ {Y : Representations.{0} Q} (i : Y ⟶ (N.functor hQ).obj (D (angular l))),
      Function.Injective (linearMap i) → ∃ p : (N.functor hQ).obj (D (angular l)) ⟶ Y, i ≫ p = 𝟙 Y)
    (ha : (X₀).IsHarishChandra)

include e₀ hk hl hr classification finite splitOff ha


/-- The full simultaneous induction at zero in all the positive
blocks has the properties needed for restriction with a common
determinant condition. -/
theorem full_angular {ψ : K →* ℤˣ} {u : K} (R : Reflection ψ u)
    (T : Orientation ψ (KX))
    (comm : ∀ Y v, T.op ((X₀).action Y v) = (X₀).action Y (T.op v)) :
    ParityTensor.Full T (X₀).action :=
  ParityTensor.Full.of_pair κ hk X₀
    (irreducible_pullback_iso e₀
      (equal_exponent_induction N hQ D blocks l hl hr (fun d hd ↦ classification d (of_regular hd)) finite splitOff))
    ha R T comm

#print axioms full_angular
end ClassicalFPP.SectionSeven.PlaneCartan
