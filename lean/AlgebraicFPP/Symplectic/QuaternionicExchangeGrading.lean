import AlgebraicFPP.Symplectic.QuaternionicExchangeGeometry
import AlgebraicFPP.Symplectic.CoordinateGrading
import ClassicalFPP.ExternalQuaternionicParameters

/-! A permutation of all axes matching the contents identifies the graded parabolics. -/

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


include he hs in
theorem map_full_cartan : (T[r,t]).map d.lie.toLieHom = (T[p,q]) := by
  let F := originalQuaternionicCartanEquiv r t
  let G := originalQuaternionicCartanEquiv p q
  have h (x : originalQuaternionicCompactCartan r t) :
      d.lie (F x).val = (G (cartan (bij) x)).val :=
    congrArg Subtype.val (d.on_cartan (bij) x)
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := F.surjective ⟨x,hx⟩
    have heq : d.lie x = (G (cartan (bij) y)).val :=
      (congrArg d.lie (congrArg Subtype.val hy).symm).trans (h y)
    exact heq.symm ▸ (G (cartan (bij) y)).property
  · intro x hx
    obtain ⟨y,hy⟩ := G.surjective ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (cartan (bij)).surjective y
    exact ⟨(F z).val,(F z).property,(h z).trans (congrArg Subtype.val hy)⟩

theorem grading_diagonal :
    (LowerAxes.compact_diagonal (c₀)).val.val = quaternionicContentGrading α β := by
  have he : originalQuaternionicCompactContentParameter p q α β =
      LowerAxes.compact_diagonal (c₀) := by
    exact ((originalQuaternionicCompactCartanEquiv p q).symm_apply_apply _).symm.trans
      (congrArg (originalQuaternionicCompactCartanEquiv p q).symm
        (originalQuaternionicCompactContentParameter_factors p q α β))
  rw [← he]
  exact originalQuaternionicCompactContentParameter_include p q α β

include he hs in
theorem grading (hc : (c₁) = (c₀) ∘ e) :
    d.lie (quaternionicContentGrading γ η) = quaternionicContentGrading α β := by
  rw [← grading_diagonal γ η,← grading_diagonal α β,hc]
  exact (congrArg Subtype.val (d.on_cartan (bij) (LowerAxes.compact_diagonal ((c₀) ∘ e)))).trans
    (congrArg (fun x : originalQuaternionicCompactCartan p q ↦ x.val.val) (diagonal (bij) (c₀)))

def content (he : RowAxes b e) (hs : Function.Surjective e) (hc : (c₁) = (c₀) ∘ e) :
    ParabolicCoordinates (R) (U) :=
  ParabolicCoordinates.of_grading d.full (R) (U) (C₀).leviPoints (C₁).leviPoints
    (d.map_full_cartan he hs) (d.grading he hs α β γ η hc)

end AxisIsomorphism
end ClassicalFPP.SectionFive
