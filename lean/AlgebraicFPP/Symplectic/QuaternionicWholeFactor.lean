import AlgebraicFPP.Symplectic.QuaternionicRowSwap
import AlgebraicFPP.Symplectic.QuaternionicExchangeModule
import AlgebraicFPP.Symplectic.QuaternionicProductFactor
import AlgebraicFPP.Symplectic.QuaternionicRestrictedWeight
import AlgebraicFPP.Symplectic.QuaternionicRows
import AlgebraicFPP.HCRealPointHermitianPairForm
import ClassicalFPP.CompactFiniteHighestWeightCut
import ClassicalFPP.ExternalQuaternionicParameters
import Batteries.Tactic.OpenPrivate

/-! The full set of quaternionic compact coordinates in its original order. -/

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
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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

open private ClassicalFPP.BottomLayerCartan.compact_isotypic_le_of_same_highestWeight
  from ClassicalFPP.CompactFiniteHighestWeightCut

/-- All the axes have been retained, in their original order.
The vector space and the form are unchanged. Equality of the two
highest weights identifies their full isotypic subspaces. -/
theorem ZeroFactor.identity (α : Weight p) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β) (i₀ : Fin p ⊕ Fin q)
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair) (μ : CompactType K[p,q])
    (ω : W[p,q]) (h23 : ABPTV.Theorem23Statement (P[p,q])) :
    ZeroFactor X μ ω h23 id (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X) := by
  let C := quaternionicContentBottomLayerCartan α β hα hβ i₀
  let Y := ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X
  refine .whole Function.surjective_id (LinearEquiv.refl ℂ X.obj.V) ?_ ?_
  · intro H
    exact ⟨H.toPairForm X (originalQuaternionicSymplecticCartanPair_real p q)
      (fun a b eq ↦ (quaternionicProductRealization p q).separating a b fun _ ↦ eq _), fun _ _ ↦ rfl⟩
  intro θ η hθ δ ξ hδ hres v
  have e : η = ξ := by
    apply (originalQuaternionicCompactCartanBasis p q).ext
    exact hres
  subst ξ
  exact ⟨fun hv ↦ ClassicalFPP.BottomLayerCartan.compact_isotypic_le_of_same_highestWeight C Y.coaction δ θ η hδ hθ hv,
    fun hv ↦ ClassicalFPP.BottomLayerCartan.compact_isotypic_le_of_same_highestWeight C Y.coaction θ δ η hθ hδ hv⟩

/-- The product rule for every initial set, including the full set.
Only proper restrictions and exchanges of the two rows require the
correspondence for a different pair. -/
theorem factor_at_axes
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) (i₀ : Fin p ⊕ Fin q)
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
    (μ : CompactType K[p,q]) {f : CartanData}
    (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
    (hlow : (D[p,q]).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
    (hμ : (D[p,q]).IsHighestWeight μ (originalQuaternionicRowWeight p q α β))
    (hf : HasFineRows α β hα hβ X f) (rows : f.Rows (quaternionicContentCoordinates α β))
    (h23 : ABPTV.Theorem23Statement (P[p,q])) (S : Set ℝ) (hS : IsLowerSet S)
    (b : Bool) (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) (he : RowAxes b e)
    (hmem : ∀ i, quaternionicContentCoordinates α β i ∈ S ↔ i ∈ Set.range e)
    (k₀ : Fin r ⊕ Fin t) (γ : Weight r) (η : Weight t) (δ : CompactType K[r,t])
    (base : Restricts e (originalQuaternionicRowWeight p q α β) (originalQuaternionicRowWeight r t γ η))
    (hδ : (D[r,t]).IsHighestWeight δ (originalQuaternionicRowWeight r t γ η)) :
    ∃ J : Representations.{0} (P[r,t]).pairCoordinates,
      HasQuaternionicParameter (p := r) (q := t) J ((f.restrict S).orient b) ∧
      ZeroFactor X μ (originalQuaternionicRowWeight p q α β) h23 e J := by
  by_cases hs : Function.Surjective e
  · cases b with
    | true =>
      obtain ⟨i,Z,hr,actual,spec⟩ := hf
      obtain ⟨hγ,hη,hw,hsite,hc⟩ := LowerAxes.at_base hα hβ he hS hmem base
      obtain ⟨E⟩ := he.exchanged hs
      exact E.exchange he hs α β hα hβ i γ η hγ hη k₀ X μ δ h23 hX hlow hμ hδ
        base hS hmem hw hsite hc Z hr actual spec
    | false =>
      have fix : f.restrict S = f := CartanData.restrict_eq_of_rows rows fun i ↦ (hmem i).mpr (hs i)
      obtain ⟨er, et⟩ := he.full hs
      subst r
      subst t
      rw [he.eq_id, fix]
      exact ⟨_,⟨hX,.inr ⟨X,α,β,hα,hβ,μ,⟨CategoryTheory.Iso.refl _⟩,hlow,hμ,hf⟩⟩,
        ZeroFactor.identity α β hα hβ i₀ X μ (originalQuaternionicRowWeight p q α β) h23⟩
  obtain ⟨i,Z,hr,actual,spec⟩ := hf
  obtain ⟨hγ,hη,hw,hs',hc⟩ := LowerAxes.at_base hα hβ he hS hmem base
  exact LowerAxes.proper_factor α β hα hβ X μ hX hlow hμ h23 i Z he hS hmem hs
    γ η hγ hη k₀ hw hs' hc δ base hδ hr actual spec

end ClassicalFPP.SectionFive
