import AlgebraicFPP.CharacterIdealPoints
import AlgebraicFPP.CharacterRemainder
import SharedGK.Modules.Structure
import ClassicalFPP.RationalSemisimple

/-! Splitting of the filtered character ideal under the full compact group. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
local notation "cU" => EnvelopingCoaction.comodule P.adjoint R.preservesBracket
variable (ζ : AlgebraicGroupLieAlgebra ℂ A → ℂ)
  (hζ : ∀ (k : WithConv (A →ₐ[ℂ] ℂ)) D, ζ (conjugateTangent k D) = ζ D)
local notation "I₀" => compactCharacterIdeal P.inclusion ζ
local notation "J₀" => Submodule.restrictScalars ℂ (I₀)
open TauCeti.UniversalEnvelopingAlgebra
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n

include hζ in
theorem character_ideal_splits (hred : IsLinearlyReductive.{0} A) :
    CharacterIdealSplits P.inclusion ζ := by
  intro n
  letI := (cU)
  haveI := pointRepresentation_semisimple R.separates hred (cU)
  let W : Subrepresentation (pointRepresentation (cU)) :=
    ⟨(F₋ n) ⊓ (J₀),fun p a ha ↦
      ⟨pbw_previous_atPoint (P := P) n p.ofConv a ha.1,
        characterIdeal_atPoint (P := P) ζ hζ p.ofConv a ha.2⟩⟩
  obtain ⟨T,hT⟩ := exists_isCompl W
  let V := (pointSubrepresentationOrderIso R.separates (cU)).symm T
  refine ⟨T.toSubmodule,?_,?_⟩
  · exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)⟩
  intro D a ha
  have h := EnvelopingCoaction.differential_adjoint P.adjoint R.preservesBracket
    D (P.inclusion D) (R.adjoint_differential D) a
  have hv : LinearMap.tensorComponent (tangentFunctional A D) ((cU).coact a) ∈ T.toSubmodule :=
    V.rid_lTensor_coact_mem (tangentFunctional A D) ha
  rw [← show LinearMap.tensorComponent (tangentFunctional A D) ((cU).coact a) =
    ⁅(i₀ (P.inclusion D) : U),a⁆ from h]
  exact hv

end ClassicalFPP.ABPTV
