import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralLowestCompactPair
import ClassicalFPP.SectionFourCentralLowestFineVector
import ClassicalFPP.OrdinaryFineConstituent

/-! Fine constituents in the selected compact Levi lowest type. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Subcomodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "P" => originalSymplecticCartanPair n
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "hK" => compactCoordinateAlgebraicPointsSeparate n
local notation "hB" => compactLeviComplexAlgebraicPointsSeparate n (signedContent μ)
local notation "Q" => (R).compactLeviTangentPair hK hB

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The selected lowest compact Levi type with its actual common-Cartan Lie action
and the full rational common compact group action. -/
def centralOriginalLowestFineGKModule
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ))) :
    Representations (C) :=
  Representations.inflate
    (centralOriginalLowestCompactLie s hs hpos μ hμ hlen hform)
    (centralOriginalLowestCompactLie_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalLowestCompactLie_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalLowestTypeRestricted s hs hpos μ hμ hlen hform τ)

theorem centralOriginalLowestFineGKModule_action
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)))
    (H : (G).cartan) (v : Fin τ.dim → ℂ) :
    letI := τ.action
    (centralOriginalLowestFineGKModule s hs hpos μ hμ hlen hform τ).action H v =
      RationalComodule.lieAction (Fin τ.dim → ℂ)
        (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H) v := by
  letI := τ.action
  let hinj := originalCompactLeviAmbient_inclusion_injective n (signedContent μ)
  let hfull : Function.Bijective (Q).inclusion :=
    ⟨(R).compactLeviTangentPair_injective hK hB hinj,
      (R).compactLeviTangentPair_full hK hB⟩
  change RationalComodule.lieAction (Fin τ.dim → ℂ)
      (((Q).fullTangentEquiv hfull).symm
        ((Q).inclusion (centralOriginalLowestCartanTangent
          s hs hpos μ hμ hlen hform H))) v = _
  have he : ((Q).fullTangentEquiv hfull).symm
      ((Q).inclusion (centralOriginalLowestCartanTangent
        s hs hpos μ hμ hlen hform H)) =
      centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H := by
    exact ((Q).fullTangentEquiv hfull).symm_apply_apply _
  exact congrArg
    (fun D ↦ RationalComodule.lieAction (Fin τ.dim → ℂ) D v) he

/-- A fine constituent occurs in the same selected compact Levi lowest type. -/
theorem centralOriginalSelectedLevi_exists_fine_constituent
    (h42 : (centralOriginalHalfRootData s hs hpos μ hμ hlen hform).Proposition42ForwardStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) :
    let Z := (originalContentBottomLayerInput n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
      X δ hX hlow hweight).selectedLevi h23
    ∃ γ : Representations (C),
      OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU) ∧
      ∃ f : γ.V →ₗ[ℂ] (Fin Z.lowestType.dim → ℂ), f ≠ 0 ∧
        γ.Intertwines
          (centralOriginalLowestFineGKModule s hs hpos μ hμ hlen hform Z.lowestType) f := by
  let Z := (originalContentBottomLayerInput n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
    X δ hX hlow hweight).selectedLevi h23
  let M := centralOriginalLowestFineGKModule s hs hpos μ hμ hlen hform Z.lowestType
  have hfixed : ∀ H : (G).cartan,
      (C).adjoint.coact H = H ⊗ₜ[ℂ] (1 : T) :=
    centralOriginalCommonCartanPair_adjoint_trivial s hs μ hlen hform
  obtain ⟨v, hv, hweightv⟩ := centralOriginalSelectedLevi_exists_full_fine_vector
    s hs hpos μ hμ hlen hform h42 h23 X δ hX hlow hweight
  have hnonzero : letI := M.coaction;
      OrdinaryInduction.fixedActionWeightSpace M hfixed ((G).lambda - (G).rhoU) ≠ ⊥ := by
    letI := M.coaction
    intro he
    have hmem : v ∈ OrdinaryInduction.fixedActionWeightSpace M hfixed
        ((G).lambda - (G).rhoU) :=
      (OrdinaryInduction.mem_fixedActionWeightSpace M hfixed
        ((G).lambda - (G).rhoU) v).mpr (by
          intro H
          rw [centralOriginalLowestFineGKModule_action
            s hs hpos μ hμ hlen hform Z.lowestType H v]
          exact hweightv H)
    rw [he] at hmem
    change v = 0 at hmem
    exact hv hmem
  exact OrdinaryInduction.exists_fine_constituent_of_weightSpace M hfixed
    ((G).lambda - (G).rhoU) hnonzero

end ClassicalFPP.SectionFour
