import AlgebraicFPP.AdjointSplitting
import AlgebraicFPP.CharacterIdealSplitting
import ClassicalFPP.ConnectedLieSubspaces
import SharedGK.RationalRepresentations.Reductivity

/-! Complete reducibility for the compact adjoint action of a connected pair. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra RationalComodule
variable {g k : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  (P : GKCoordinates A g) [R : P.Presentation]
local notation "cU" => EnvelopingCoaction.comodule P.adjoint R.preservesBracket

/-- For a connected compact group the adjoint action of its Lie
algebra on the full enveloping algebra is completely reducible. -/
theorem adjoint_splits [FiniteDimensional ℂ g] (hc : ∀ x : A, x*x = x → x = 0 ∨ x = 1) :
    AdjointSplits P.inclusion := by
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := (cU)
  haveI := pointRepresentation_semisimple R.separates R.linearReductivity (cU)
  have he (D : AlgebraicGroupLieAlgebra ℂ A) (a : U) :
      LinearMap.tensorComponent (tangentFunctional A D) ((cU).coact a) =
        ⁅(i₀ (P.inclusion D) : U),a⁆ :=
    EnvelopingCoaction.differential_adjoint P.adjoint R.preservesBracket
      D (P.inclusion D) (R.adjoint_differential D) a
  intro S hs
  let N := lieStableSubcomoduleOfConnected R.separates hc S (by
    intro D a ha
    change LinearMap.tensorComponent (tangentFunctional A D) ((cU).coact a) ∈ S
    rw [he]
    exact hs D a ha)
  let W := pointSubrepresentationOrderIso R.separates (cU) N
  obtain ⟨T,hT⟩ := exists_isCompl W
  let V := (pointSubrepresentationOrderIso R.separates (cU)).symm T
  refine ⟨T.toSubmodule,?_,?_⟩
  · exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)⟩
  intro D a ha
  rw [← he]
  exact V.rid_lTensor_coact_mem (tangentFunctional A D) ha

end ABPTV

end ClassicalFPP
