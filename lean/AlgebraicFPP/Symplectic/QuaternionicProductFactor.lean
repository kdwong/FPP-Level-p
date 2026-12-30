import AlgebraicFPP.Symplectic.PacketFirstConstituent
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.QuaternionicSecondReal
import AlgebraicFPP.Symplectic.QuaternionicProductWeights
import AlgebraicFPP.Symplectic.GradedSummandInduction
import AlgebraicFPP.Symplectic.QuaternionicGradeDifference
import AlgebraicFPP.Symplectic.QuaternionicFactorInput
import AlgebraicFPP.Symplectic.QuaternionicCutSelection
import AlgebraicFPP.Symplectic.QuaternionicCutLowest
import AlgebraicFPP.Symplectic.QuaternionicCompactCountable
import AlgebraicFPP.Symplectic.QuaternionicLowerRecovery
import AlgebraicFPP.Symplectic.LeviProductFactors
import AlgebraicFPP.Symplectic.LeviProductSubquotient
import ClassicalFPP.SectionFiveQuaternionicProductConnected

/-! The zero block for a proper initial set of quaternionic contents. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3600000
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

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

attribute [local instance 100] LieRing.ofAssociativeRing
namespace LowerAxes

variable {r t : ℕ} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {S : Set ℝ}
local notation "ω" => originalQuaternionicRowWeight p q α β
local notation "c" => quaternionicContentCoordinates α β
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "B₀" => originalQuaternionicFullWeightBasis p q
local notation "λ₀" => originalQuaternionicContentWeight p q α β

include hX hlow hμ in
/-- Restriction to the zero block, with the real infinitesimal
character, the two rows and the full shifted character of the
retained module determined by those of the original module. -/
theorem proper_factor
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ω) (λ₀))
    {b : Bool} (he : RowAxes b e)
    (hS : IsLowerSet S) (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range e)
    (hn : ¬Function.Surjective e)
    (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η) (k₀ : Fin r ⊕ Fin t)
    (hw : ∀ i, Sum.elim γ η i = Sum.elim α β (e i))
    (hs : siteAt γ η = siteAt α β ∘ e)
    (hc : quaternionicContentCoordinates γ η = (c) ∘ e)
    (δ : CompactType K[r,t])
    (base : Restricts e (ω) (originalQuaternionicRowWeight r t γ η))
    (hδ : (D[r,t]).IsHighestWeight δ (originalQuaternionicRowWeight r t γ η))
    {f : CartanData} (hr : ∀ i, ((B₀).repr (Z.parameter + (R).rhoU) i).im = 0)
    (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((B₀).repr (Z.parameter + (R).rhoU) i).re)) :
    ∃ H : Representations.{0} (P[r,t]).pairCoordinates,
      HasQuaternionicParameter (p := r) (q := t) H ((f.restrict S).orient b) ∧
      ZeroFactor X μ (ω) h23 e H := by
  proof_checkpoint "proper factor: cut"
  have sel := cut_selection α β hα hβ X μ hX hlow hμ h23 i₀ Z hS hsel hn
  refine sel.elim fun B rs ↦ rs.elim fun br rs ↦ rs.elim fun bh rs ↦ ?_
  letI := br
  letI := bh
  refine rs.elim fun Q rs ↦ rs.elim fun inst rs ↦ ?_
  letI := inst
  refine Exists.elim rs fun T rs ↦ rs.elim fun J rs ↦ rs.elim fun N info ↦ ?_
  have hμ' := info.1
  have hω := info.2.1
  have ht := info.2.2.2.1
  have axes := info.2.2.2.2.1
  have rel := info.2.2.2.2.2
  proof_checkpoint "proper factor: geometry"
  have prod := proper_factor_coordinates α β hα hβ i₀ S hS b e he hsel hn γ η hγ hη k₀ hc Q T ht
  refine Exists.elim prod fun A rs ↦ rs.elim fun l rs ↦ rs.elim fun ar rs ↦ rs.elim fun ah rs ↦ ?_
  letI := ar
  letI := ah
  refine rs.elim fun lr rs ↦ rs.elim fun lc rs ↦ ?_
  letI := lr
  letI := lc
  refine rs.elim fun P₂ rs ↦ rs.elim fun r₂ rs ↦ ?_
  letI := r₂
  refine Exists.elim rs fun Γ rs ↦ rs.elim fun E data ↦ ?_
  have geom := data.1
  have hinc := data.2
  proof_checkpoint "proper factor: real"
  letI := quaternionicProduct_secondCountable r t
  have real := quaternionic_second_real (A := A) T E
  let V := J.selectedLevi h23
  proof_checkpoint "proper factor: decomposition"
  obtain ⟨Y,W,L,hY,hW,hcoord,hlie⟩ := E.factors (quaternionicProductRealization r t)
    real V.inducing V.harishChandra V.irreducible
  proof_checkpoint "proper factor: weights"
  have weights := product_weights (A := A) T he E.coordinates real geom
  have wprod := (congrArg (ProductWeights (A := A) T e) hcoord.symm).mp weights
  proof_checkpoint "proper factor: lowest"
  have lowestY := lowest T L real wprod he.injective axes base hs V.lowest
    (hω.symm.trans V.weight_shift) hδ
  proof_checkpoint "proper factor: grading"
  let d := Contents.lowerSelection α β γ η he hsel hc
  let D₀ := Contents.realization α β hα hβ i₀
  let D₁ := Contents.realization γ η hγ hη k₀
  let C₁ := quaternionicContentBottomLayerCartan γ η hγ hη k₀
  let Q₁ := quaternionicContentProperParabolic γ η hγ hη k₀
  let z := LieSubalgebra.inclusion Q₁.cartan_le_levi Q₁.grading
  have hz : (E.lie (Q₁.grading.val,0)).val = (R).grading.val - Q.grading.val :=
    (hinc z).symm.trans (Contents.difference α β hα hβ i₀ γ η hγ hη k₀ he hsel hc Q T ht)
  let F₀ : GradedSummand (A := A) (R) Q Q₁ P₂ :=
    ⟨E.coordinates,E.lie,⟨E.inclusion,E.adjoint⟩,hz⟩
  proof_checkpoint "proper factor: induction"
  have induce := F₀.induction N (d.inclusion D₀ D₁) hinc
    (Q₁.leviPairConjugation C₁.realAdjoint).coordinate C₁.leviConnected
  proof_checkpoint "proper factor: inducing module"
  have step₀ := first_constituent_of_packet
    (A := A) (S := P₂) (P₁ := P[r,t]) (Q := Q) («R» := (R)) (N := N) (U := Q₁)
    (i := d.inclusion D₀ D₁) rel L
    C₁.ambientPoints (quaternionicCompactProductCoordinate_connected r t) hY V.irreducible.1
    F₀.lie hlie induce
  proof_checkpoint "proper factor: specialize packet"
  have step₃ := step₀ Z.harishChandra Z.irreducible
  proof_checkpoint "proper factor: choose"
  refine step₃.elim fun M hm ↦ hm.2.2.1.elim fun g hg ↦ ?_
  proof_checkpoint "proper factor: parameter"
  have hf := Contents.recover_lower α β hα hβ i₀ γ η hγ hη k₀ Z d (flip := b)
    he hS hsel hw δ hY lowestY hδ M hm.1 hm.2.1 hm.2.2.2 g hg.1 hg.2 hr rows spec
  proof_checkpoint "proper factor: conclusion"
  exact ⟨_,⟨hY,.inr ⟨Y,γ,η,hγ,hη,δ,⟨CategoryTheory.Iso.refl _⟩,lowestY,hδ,hf⟩⟩,
    .product J hμ' hω axes L real hW wprod⟩

end LowerAxes
end ClassicalFPP.SectionFive
