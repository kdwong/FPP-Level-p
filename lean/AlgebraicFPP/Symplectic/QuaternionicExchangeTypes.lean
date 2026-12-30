import AlgebraicFPP.Symplectic.QuaternionicExchangeHighest
import AlgebraicFPP.Symplectic.CoordinateForm
import AlgebraicFPP.HCRealPointHermitianPairForm
import ClassicalFPP.CompactFiniteHighestWeightCut
import Batteries.Tactic.OpenPrivate

/-! The invariant form and the isotypic subspaces under a full row permutation. -/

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


open private ClassicalFPP.BottomLayerCartan.compact_isotypic_le_of_same_highestWeight
  from ClassicalFPP.CompactFiniteHighestWeightCut

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {U : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair r t) B}
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData r t) U)
  (hL : AlgebraicPointsSeparate (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra r t))

include C he hs in
theorem isotypic (X : Representations.{0} (P[p,q]).pairCoordinates)
    (θ : CompactType K[p,q]) (μ : W[p,q]) (hθ : (D[p,q]).IsHighestWeight θ μ)
    (δ : CompactType K[r,t]) (ν : W[r,t]) (hδ : (D[r,t]).IsHighestWeight δ ν)
    (hr : Restricts e μ ν) :
    δ.isotypic (d.full.pull hL X).coaction = θ.isotypic X.coaction := by
  let ρ := (d.full.pull hL X).coaction
  have ht := (d.highest he hs θ hr).mpr hθ
  have eq : δ.isotypic ρ = (changeType θ).isotypic ρ :=
    le_antisymm
      (ClassicalFPP.BottomLayerCartan.compact_isotypic_le_of_same_highestWeight C ρ δ _ ν hδ ht)
      (ClassicalFPP.BottomLayerCartan.compact_isotypic_le_of_same_highestWeight C ρ _ δ ν ht hδ)
  refine eq.trans ?_
  dsimp only [ρ,Identifies.pull]
  rw [pairCoordinateTransport_coaction]
  exact compactType_isotypic_corestrict_eq (φ) d.coordinate.injective θ X.coaction

include C he hs in
theorem whole (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
    (μ : CompactType K[p,q]) (ω : W[p,q]) (h23 : ABPTV.Theorem23Statement (P[p,q])) :
    ZeroFactor X μ ω h23 e
      (d.full.pull hL (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X)) := by
  let Y := ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X
  refine .whole hs (LinearEquiv.refl ℂ Y.V) ?_ ?_
  · intro F
    exact d.full.pull_form hL (quaternionicRealStructure p q)
      (quaternionicRealStructure r t) d.realLie d.realGroup Y
      (F.toPairForm X (originalQuaternionicSymplecticCartanPair_real p q)
        (fun a b eq ↦ (quaternionicProductRealization p q).separating a b fun _ ↦ eq _))
  intro θ η hθ δ ξ hδ hr v
  have hh := d.isotypic he hs C hL Y θ η hθ δ ξ hδ hr
  change v ∈ δ.isotypic (d.full.pull hL Y).coaction ↔ v ∈ θ.isotypic Y.coaction
  rw [hh]

end AxisIsomorphism
end ClassicalFPP.SectionFive
