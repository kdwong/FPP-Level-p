import SharedGK.Modules.Basic
import ClassicalFPP.DegreeZeroCompactCartanComparison
import ClassicalFPP.DegreeZeroGradingWeights
import ClassicalFPP.Theorem23SelectedConstituent
import ClassicalFPP.DegreeZeroShiftedIsotypic
import ClassicalFPP.DegreeZeroLeviUniqueness
import ClassicalFPP.LowestTypeShiftedNorm
import ClassicalFPP.CompactTypeTransport

noncomputable section

set_option maxHeartbeats 1000000

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open LieAlgebra ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

/-- In compact degree zero every Levi highest weight is an ambient
compact highest weight. Extension is along the inverse of the
coordinate restriction. -/
theorem exists_ambientType_of_degreeZero_leviHighestWeight
    (hdeg : Q.degree = 0) (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ ξ := by
  have hcoord : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg,
      Q.restriction_surjective⟩
  let e : A ≃ₐc[ℂ] B := BialgEquiv.ofBijective Q.restriction hcoord
  let c := corestrictRationalComodule e.symm.toBialgHom.toCoalgHom τ.action
  let δ : CompactType A₀ :=
    { dim := τ.dim
      action := c
      simple := by
        let O := corestrictSubcomoduleOrderIso e.symm.toBialgHom.toCoalgHom e.symm.injective τ.action
        refine ⟨τ.simple.1, fun S ↦ ?_⟩
        rcases τ.simple.2 (O.symm S) with h | h
        · exact Or.inl (by simpa only [O.apply_symm_apply, O.map_bot] using congrArg O h)
        · exact Or.inr (by simpa only [O.apply_symm_apply, O.map_top] using congrArg O h) }
  let T := P.compactTypeGKModule C.ambientPoints δ
  let c' := corestrictRationalComodule Q.restriction.toCoalgHom δ.action
  have hT' : c' = τ.action :=
    corestrictRationalComodule_equiv_cancel e.symm τ.action
  have hact (t : AlgebraicGroupLieAlgebra ℂ B) (v : Fin τ.dim → ℂ) :
      T.action ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t) v =
        (letI := τ.action; lieAction (B := B) (Fin τ.dim → ℂ) t v) := by
    have hd := C.corestricted_compactType_differential δ t v
    change T.action ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t) v =
      LinearMap.tensorComponent (tangentFunctional B t) (c'.coact v) at hd
    rw [hT'] at hd
    exact hd
  have hi (t : AlgebraicGroupLieAlgebra ℂ B) :
      ((Q.compactLieAtLeviGroup C.ambientPoints).inclusion t : 𝔤) =
        Q.ambientPair.inclusion t :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t
  have hsurj := Q.compactLieAtLeviGroup_full_of_restriction_bijective C.ambientPoints hcoord
  obtain ⟨v, hv, hcart, hpos⟩ := hτ
  refine ⟨δ, (P.compactTypeGKModule_highest_iff C.ambientPoints D δ ξ).mpr ⟨v, hv, ?_, ?_⟩⟩
  · intro H
    have hH : (Q.compactLieAtLeviGroup C.ambientPoints).inclusion (C.tangent H) = (H : P.k) :=
      Subtype.ext ((hi (C.tangent H)).trans
        ((DFunLike.congr_fun Q.levi_inclusion (C.tangent H)).symm.trans (C.tangent_eq H)))
    rw [← hH, hact]
    exact hcart H
  · intro Y
    obtain ⟨t, ht⟩ := hsurj (Y : P.k)
    have hm : Q.ambientPair.inclusion t ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl :=
      ⟨Y, Y.property, (congrArg Subtype.val ht).symm.trans (hi t)⟩
    rw [← ht, hact]
    exact hpos t hm

theorem exists_degreeZero_normalizedTypeHom
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    letI := corestrictRationalComodule Q.restriction.toCoalgHom δ.action
    letI := (Q.normalizedLevi Z).coaction
    ∃ f : Hom ℂ B (Fin δ.dim → ℂ) (Q.normalizedLevi Z).V, f.toLinearMap ≠ 0 := by
  let ρ := Q.restriction.toCoalgHom
  have hρ := Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  obtain ⟨σ, _, hσ, e₀, he₀⟩ := C.exists_restrictedType_of_highestWeight hρ δ _ hδ
  let τ' := characterTwistLeviType (χ) τ
  have hτ' : C.IsLeviHighestWeight τ' (ξ + C.noncompactShift) :=
    (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  letI := σ.action
  letI := τ'.action
  obtain ⟨e₁, he₁⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight σ.simple τ'.simple _ hσ hτ'
  have hf : τ'.Occurs (Q.normalizedLevi Z).coaction := by
    rw [C.normalizedLevi_coaction_of_degree_zero hdeg Z]
    exact (characterTwistLeviType_occurs_iff (χ) τ Z.coaction).mpr hocc
  letI := corestrictRationalComodule ρ δ.action
  letI := (Q.normalizedLevi Z).coaction
  obtain ⟨f, hf⟩ := hf
  let E₀ : Hom ℂ B (Fin δ.dim → ℂ) (Fin σ.dim → ℂ) := ⟨e₀.toLinearMap, he₀⟩
  let E₁ : Hom ℂ B (Fin σ.dim → ℂ) (Fin τ'.dim → ℂ) := ⟨e₁.toLinearMap, he₁⟩
  refine ⟨f.comp (E₁.comp E₀), fun hz ↦ hf (LinearMap.ext (fun w ↦ ?_))⟩
  obtain ⟨v, rfl⟩ := (e₁.surjective.comp e₀.surjective) w
  exact LinearMap.congr_fun hz v

theorem degreeZero_leviHighestOccurrence_of_normalizedTypeHom
    (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair)
    (κ : CompactType A₀) (γ : C.Weight) (hγ : D.IsHighestWeight κ γ)
    (f : letI := corestrictRationalComodule Q.restriction.toCoalgHom κ.action
      letI := (Q.normalizedLevi Z).coaction
      Hom ℂ B (Fin κ.dim → ℂ) (Q.normalizedLevi Z).V)
    (hf : letI := corestrictRationalComodule Q.restriction.toCoalgHom κ.action
      letI := (Q.normalizedLevi Z).coaction
      f.toLinearMap ≠ 0) :
    ∃ σ : LeviCompactType B, C.IsLeviHighestWeight σ γ ∧
      σ.Occurs (Q.normalizedLevi Z).coaction := by
  let ρ := Q.restriction.toCoalgHom
  have hρ := Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg
  obtain ⟨σ, _, hσ, e, he⟩ := C.exists_restrictedType_of_highestWeight hρ κ γ hγ
  letI := corestrictRationalComodule ρ κ.action
  letI := σ.action
  letI := (Q.normalizedLevi Z).coaction
  let E : Hom ℂ B (Fin σ.dim → ℂ) (Fin κ.dim → ℂ) :=
    ⟨e.symm.toLinearMap, by
      apply LinearMap.ext
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      change e.symm.toLinearMap.rTensor B (σ.action.coact (e v)) =
        (corestrictRationalComodule ρ κ.action).coact (e.symm (e v))
      rw [← show e.toLinearMap.rTensor B ((corestrictRationalComodule ρ κ.action).coact v) =
        σ.action.coact (e v) from LinearMap.congr_fun he v, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp, LinearEquiv.symm_comp, LinearMap.rTensor_id,
        LinearMap.id_apply, e.symm_apply_apply]⟩
  refine ⟨σ, hσ, f.comp E, fun h ↦ hf (LinearMap.ext (fun v ↦ ?_))⟩
  have hv := LinearMap.congr_fun h (e v)
  change f (e.symm (e v)) = 0 at hv
  rwa [e.symm_apply_apply] at hv

end ClassicalFPP.BottomLayerCartan
