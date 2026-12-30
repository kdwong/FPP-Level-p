import AlgebraicFPP.Symplectic.QuaternionicLowerCentre
import AlgebraicFPP.Symplectic.QuaternionicFullTrace
import AlgebraicFPP.Symplectic.FibreReordered
import ClassicalFPP.SectionFiveQuaternionicChosenRho

/-! Regular orders and the radical half-sum on the retained axes. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))
open SymplecticSum

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q

local notation "D" => realization α β hα hβ i₀
variable (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)
local notation "J" => Fin r ⊕ Fin t
local notation "c₁" => quaternionicContentCoordinates γ η
local notation "Q₁" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "b₁" => originalQuaternionicFullWeightBasis r t
local notation "a₁" => coordinateBasis r t
local notation "D₁" => realization γ η hγ hη k₀

theorem coordinate_order :
    Function.Injective (fun i ↦ ((a).repr (Q).C.positiveElement i).re) := by
  obtain ⟨e,he,-,-⟩ := quaternionicContentCompatiblePositiveCartan_order α β hα hβ
  intro i k h
  obtain ⟨m,rfl⟩ := e.surjective i
  obtain ⟨n,rfl⟩ := e.surjective k
  apply congrArg e
  apply he.injective
  change ((a).dualBasis (e m) (Q).C.positiveElement).re =
    ((a).dualBasis (e n) (Q).C.positiveElement).re
  rw [Basis.dualBasis_apply,Basis.dualBasis_apply]
  exact h

theorem heights_injective :
    Function.Injective ((D).height ((j) (Q).C.positiveElement)) := by
  intro i k h
  rw [(D).height_eq (j) (a) (matrix_unit α β hα hβ i₀),
    (D).height_eq (j) (a) (matrix_unit α β hα hβ i₀)] at h
  exact coordinate_order α β hα hβ i₀ h

theorem lower_rho {S : Set ℝ} {e : J → I}
    (he : Function.Injective e) (hS : IsLowerSet S)
    (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range e) (hc : (c₁) = (c) ∘ e)
    {σ : Equiv.Perm J} (hσ : ∀ i, (c₁) (σ i) = (c₁) i) (k : J) :
    (b₁).repr (Q₁).rhoU k = (b).repr (Q).rhoU (e (σ k)) := by
  have hw : (c) (e (σ k)) = (c₁) k := (congrFun hc _).symm.trans (hσ k)
  obtain ⟨hl,hm⟩ := LowerAxes.lower_equal he hS hsel k
  rw [rho_repr γ η hγ hη k₀,rho_repr α β hα hβ i₀,
    traceEntry_count,traceEntry_count,hw,hc,Function.comp_apply,hl,hm]

end ClassicalFPP.SectionFive.Contents
