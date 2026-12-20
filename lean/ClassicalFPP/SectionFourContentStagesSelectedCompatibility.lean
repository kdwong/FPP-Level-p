import ClassicalFPP.SectionFourContentStagesRelativeSelection
import ClassicalFPP.SectionFourPacketStagesCorrespondence
import ClassicalFPP.SectionFourContentStagesRho

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem subquotient_transport_inducing_iso
    {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} {Y U V : PairModule.{0} P} (e : U ≅ V)
    (h : SectionThree.IsPairSubquotient Y V) : SectionThree.IsPairSubquotient Y U := by
  obtain ⟨M, i, q, hi, hq⟩ := h
  refine ⟨M, i ≫ e.inv, q, ?_, hq⟩
  have he : Function.LeftInverse (PairModule.linearMap e.hom) (PairModule.linearMap e.inv) := by
    intro v
    exact LinearMap.congr_fun (congrArg (fun f ↦ PairModule.linearMap f) e.inv_hom_id) v
  exact he.injective.comp hi

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Wgt" => Module.Dual ℂ (D).h
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "α₁" => @Sub.sub (Wgt) inferInstance (α) ((Q₁).rhoU.comp (C₁).includeCompact)
local notation "α₂" => @Sub.sub (Wgt) inferInstance (α) ((Q₂).rhoU.comp (C₂).includeCompact)

/-- The actual selected outer module is the selected relative-induction
subquotient of the originally selected fine module. The proof uses the
supplied universal packet correspondence and its stages diagram, together
with the proved actual relative half-sum identity. -/
theorem contentTransform_selected_relative_compatibility
    (h23 : Theorem23PacketStagesStatement (P))
    {V : Type} [AddCommGroup V] [Module ℂ V] {X : HCModule (P) V}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : X.IsIrreducible) (hδ : (D).IsLowest X.compactAction δ)
    (hweight : (D).IsHighestWeight δ (ωμ))
    (Z₁ : CorrespondingLeviDatum (C₁) X (ωμ) (α))
    (Z₂ : CorrespondingLeviDatum (C₂) X (ωμ) (α)) :
    RelativePacketSubquotient (N) (C₂) (α₂) Z₁.inducing Z₂.inducing := by
  obtain ⟨W, hW, hsub, _⟩ := contentTransform_selected_outer_relative_inducing
    n μ hμ hc F hmono hodd hs h23.2.1 Z₂
  have hparam : @Sub.sub (Wgt) inferInstance (α₂) (relativeCartanRho (N) (C₁)) = (α₁) := by
    apply LinearMap.ext
    intro T
    have hρ := LinearMap.congr_fun
      (contentStages_relativeCartanRho n μ hμ hc F hmono hodd hs) T
    change (α) T - (Q₂).rhoU ((C₂).includeCompact T) - relativeCartanRho (N) (C₁) T =
      (α) T - (Q₁).rhoU ((C₁).includeCompact T)
    change relativeCartanRho (N) (C₁) T = (Q₁).rhoU ((C₁).includeCompact T) -
      (Q₂).rhoU ((C₂).includeCompact T) at hρ
    rw [hρ]
    ring
  have hW' : InLeviAdmissiblePacket (C₁) (α₁) W :=
    Eq.mp (congrArg (fun ζ : Wgt ↦ InLeviAdmissiblePacket (C₁) ζ W) hparam) hW
  obtain ⟨e⟩ := selectedFine_iso_relative_inducing h23 (N) δ hX hδ hweight
    (originalContentBottomCartan_isLambdaA n μ hμ hc)
    (originalContentBottomCartan_contains n μ hμ hc)
    (contentTransformBottomCartan_contains n μ hμ F hmono hodd hs)
    Z₁ Z₂ W hW' hsub
  exact ⟨subquotient_transport_inducing_iso
    (((N).relative.rightInductionFunctor (Q₂).levi_preservesBracket
      (N).relative.degree).mapIso e) hsub.1, hsub.2⟩

end ClassicalFPP.SectionFour
