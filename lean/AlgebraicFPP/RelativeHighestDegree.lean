import ClassicalFPP.NestedRelativeGrading
import ClassicalFPP.SpectralPartEigenbasis

/-! Concentration in one degree at the boundary of the relative grading inequality. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.NestedNormalizedParabolicData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

local notation "R" => N.relative
local notation "Y" n:arg Z:arg => ((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z

open Module Submodule in
private theorem positive_degree
    {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (A : Module.End ℂ V) (b : Module.Basis I ℂ V) (w : I → ℂ)
    (hb : ∀ i, A (b i) = w i • b i)
    {n : ℕ} (S : Set.powersetCard I n)
    (hS : S.val = Finset.univ.filter fun i ↦ 0 < (w i).re) :
    n = Module.finrank ℂ (⨆ z ∈ {z : ℂ | 0 < z.re}, A.eigenspace z : Submodule ℂ V) := by
  let T := {z : ℂ | 0 < z.re}
  have hli : LinearIndependent ℂ (fun i : {i // w i ∈ T} ↦ b i.val) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [← LieCochain.span_subtype_eq_spectralPart A T b w hb,
    finrank_span_eq_card hli,Fintype.card_subtype]
  exact (show S.val.card = n from S.property).symm.trans (congrArg Finset.card hS)

/-- At equality of the highest grading, every occurrence is confined to a
single degree. This degree depends on the compact tangent quotient alone. -/
theorem degree_of_highest_grading
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{0} Q₁.leviPair) (L : Representations.{0} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight)
    (hζ : C₂.IsLeviHighestWeight σ ζ)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (hs : ∀ v, Z.action Q₁.gradingInLevi v = ξ₁ C₁.compactGrading • v)
    (heq : (ζ C₁.compactGrading).re = (ξ₂ C₁.compactGrading).re) :
    n = Module.finrank ℂ (⨆ z ∈ {z : ℂ | 0 < z.re},
      (N.relativeCompactTangentQuotientGrading C₂.leviPoints
        (C₁.tangent C₁.compactGrading)).eigenspace z :
      Submodule ℂ (N.relativeCompactTangentQuotient C₂.leviPoints)) := by
  let G := C₁.compactGrading
  let t := C₁.tangent G
  have ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi := C₁.levi_inclusion_tangent_compactGrading
  obtain ⟨ι,fι,b,w,S,χ,v,hb,_,_,_,_,hS,_⟩ :=
    N.relativeSubquotient_commonCartan_weight_at_gradingEquality C₁ C₂ hu hsum Z L n hL σ hσ ζ hζ
      (fun _ : Unit ↦ G) () rfl (fun _ ↦ ξ₁ G) (fun _ y ↦ ht.symm ▸ hs y)
      μ ξ₁ ξ₂ hshift₁ hshift₂ rfl heq
  letI := fι
  exact positive_degree _ b (w G) (hb G) S hS

end SectionFour.NestedNormalizedParabolicData

end ClassicalFPP
