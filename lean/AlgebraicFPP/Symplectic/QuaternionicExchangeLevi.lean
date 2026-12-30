import AlgebraicFPP.Symplectic.QuaternionicExchangeGrading
import AlgebraicFPP.Symplectic.QuaternionicLowerParameter
import AlgebraicFPP.Symplectic.FibreRestriction

/-! Reindexing the general linear factors of the content Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t
local notation "W[" r "," t "]" => Module.Dual ℂ (originalQuaternionicCompactCartan r t)
open WithConv ClassicalFPP.RationalComodule
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance

variable {p q r t : ℕ}

open ClassicalFPP.SectionTen

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G[" r "," t "]" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))
local notation "A[" r "," t "]" => ℂ ⊗[ℝ] K[r,t]
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool}

namespace AxisIsomorphism

variable (d : AxisIsomorphism e) (he : RowAxes b e) (hs : Function.Surjective e)
local notation "bij" => (show Function.Bijective e from ⟨he.injective,hs⟩)
local notation "φ" => d.coordinate.toBialgHom.toCoalgHom
local notation "changeType" => corestrictCompactType (φ) d.coordinate.injective

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q) (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)

local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "U" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "C₀" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "C₁" => quaternionicContentBottomLayerCartan γ η hγ hη k₀
local notation "c₀" => quaternionicContentCoordinates α β
local notation "c₁" => quaternionicContentCoordinates γ η
local notation "ω₀" => originalQuaternionicRowWeight p q α β
local notation "ω₁" => originalQuaternionicRowWeight r t γ η
local notation "T[" r "," t "]" => quaternionicFullCartan (signaturePlaneSign (Fin r) (Fin t))
  (signaturePlaneSign_square _ _)


open PolarRestriction

variable {S : Set ℝ}
  (hsel : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e)
  (hc : quaternionicContentCoordinates γ η = quaternionicContentCoordinates α β ∘ e)

local notation "M₀" => Contents.realization α β hα hβ i₀
local notation "M₁" => Contents.realization γ η hγ hη k₀
local notation "a" => Contents.lowerSelection α β γ η he hsel hc
local notation "D" => d.content α β hα hβ i₀ γ η hγ hη k₀ he hs hc

/-- With every axis retained, extension of a matrix on the selected
fibres is ordinary reindexing. -/
theorem on_levi (x : (U).l) :
    (a).inclusion (M₀) (M₁) x = (D).levi x := by
  apply (M₀).inj
  change (M₀).matrix ((a).extension (M₀) (M₁) x) = _
  rw [Fibre.Selection.extension_matrix]
  ext i j
  obtain ⟨k,rfl⟩ := hs i
  obtain ⟨l,rfl⟩ := hs j
  have heq : d.lie x.val = ((D).levi x).val := (D).levi_eq x
  refine ((a).extended_entry ((M₁).matrix x) k l).trans ?_
  rw [Contents.matrix_levi,Contents.matrix_levi,← heq]
  exact (d.entry x.val k l).symm

end AxisIsomorphism
end ClassicalFPP.SectionFive
