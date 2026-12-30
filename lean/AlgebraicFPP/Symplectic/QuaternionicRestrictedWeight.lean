import AlgebraicFPP.Symplectic.LowerRowWeights
import AlgebraicFPP.Symplectic.QuaternionicRadicalShift

/-! Determination of the lower row weights from the prescribed restriction. -/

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


namespace LowerAxes

theorem at_base {α : Weight p} {β : Weight q} {γ : Weight r} {η : Weight t}
    {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool} {S : Set ℝ}
    (hα : Antitone α) (hβ : Antitone β) (he : RowAxes b e) (hS : IsLowerSet S)
    (hsel : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e)
    (base : ∀ i, originalQuaternionicRowWeight p q α β (B[p,q] (e i)) =
      originalQuaternionicRowWeight r t γ η (B[r,t] i)) :
    Antitone γ ∧ Antitone η ∧ (∀ i, Sum.elim γ η i = Sum.elim α β (e i)) ∧
      siteAt γ η = siteAt α β ∘ e ∧
      quaternionicContentCoordinates γ η = quaternionicContentCoordinates α β ∘ e := by
  have hw (i) : Sum.elim γ η i = Sum.elim α β (e i) := by
    have h := (base i).symm
    rw [Contents.row_eval,Contents.row_eval,row_cast,row_cast] at h
    exact_mod_cast h
  obtain ⟨u,v,hu,hv,h₁,hs,h₂⟩ := restrict_weights hα hβ he hS hsel
  have eu : u = γ := funext fun i ↦ (h₁ (.inl i)).trans (hw _).symm
  have ev : v = η := funext fun i ↦ (h₁ (.inr i)).trans (hw _).symm
  subst u
  subst v
  exact ⟨hu,hv,hw,hs,funext h₂⟩

end LowerAxes
end ClassicalFPP.SectionFive
