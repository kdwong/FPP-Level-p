import ClassicalFPP.OrdinaryCompletedRestriction
import ClassicalFPP.CompletedRestrictionTensor
import ClassicalFPP.PairFiniteDualRestriction

noncomputable section
open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (X : Representations.{u} P)

local instance ordinaryCompletedTensorFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (restrictCompact r T)) hB
local notation "Y" => Functor.obj (G) X
local notation "η" => ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ
local notation "e" => completedRestrictionTensorDualIso
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T

/-- The inverse completed tensor identity sends regular elementary tensors to regular vectors. -/
theorem completedRestrictionTensorInverse_regular (x : X.V) (φ : Module.Dual ℂ T.V) :
    linearMap (e).inv (linearMap (η X) x ⊗ₜ[ℂ] φ) =
      linearMap (η (Y)) (x ⊗ₜ[ℂ] φ) := by
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ (Y)
  exact (completedRestrictionTensorInverseFull_tmul D hD hDfin S hS hSfin r hP hQ X
    i₀ h₀ hC hB T (linearMap (η X) x) φ).trans
      (regularCompletionTensorDualEquiv_symm_regularMap_tmul D hD hDfin i₀ h₀ hP hC T X x φ)

/-- The completed tensor identity agrees with ordinary restriction on regular vectors. -/
theorem completedRestrictionTensorForward_regular (x : X.V) (φ : Module.Dual ℂ T.V) :
    linearMap (e).hom (linearMap (η (Y)) (x ⊗ₜ[ℂ] φ)) =
      linearMap (η X) x ⊗ₜ[ℂ] φ := by
  exact (congrArg (linearMap (e).hom)
    (completedRestrictionTensorInverse_regular D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T X x φ)).symm.trans
    (completedRestrictionTensor_left_inv D hD hDfin S hS hSfin r hP hQ X
      i₀ h₀ hC hB T (linearMap (η X) x ⊗ₜ[ℂ] φ))

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary and completed tensor identities commute with their natural regular map. -/
theorem ordinaryRestrictionToCompleted_tensor :
    η (Y) ≫ (e).hom =
      (restrictCompactTensorDualIso r hC hB T).hom.app X ≫ (G₀).map (η X) := by
  apply Representations.hom_ext
  apply TensorProduct.ext'
  intro x φ
  exact completedRestrictionTensorForward_regular D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB T X x φ

end ClassicalFPP.PairHecke
