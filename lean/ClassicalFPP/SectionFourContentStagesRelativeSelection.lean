import ClassicalFPP.SectionFourContentStagesRelativeRoots

noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "W" => Module.Dual ℂ (D).h
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "α₂" => @Sub.sub (W) inferInstance
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))
  ((Q₂).rhoU.comp (C₂).includeCompact)

/-- Apply the supplied reductive lowest-type correspondence to the
already-selected actual outer representation. The resulting inner
representation is an actual irreducible Harish--Chandra module, and
the outer representation is its selected relative-induction subquotient.
No original fine inducing representation is identified by invariants. -/
theorem contentTransform_selected_outer_relative_inducing
    (hrel : Theorem23ReductiveLowestTypeStatement (P))
    {V : Type} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction (P) V}
    (Z₂ : CorrespondingLeviDatum (C₂) X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))) :
    ∃ Z₁ : GKModule.{0} (Q₁).leviPair,
      InLeviAdmissiblePacket (C₁) ((α₂) - relativeCartanRho (N) (C₁)) Z₁ ∧
        RelativePacketSubquotient (N) (C₂) (α₂) Z₁ Z₂.inducing ∧
        ∀ Z₁' : GKModule.{0} (Q₁).leviPair,
          InLeviAdmissiblePacket (C₁) ((α₂) - relativeCartanRho (N) (C₁)) Z₁' →
          RelativePacketSubquotient (N) (C₂) (α₂) Z₁' Z₂.inducing → Nonempty (Z₁ ≅ Z₁') := by
  have hparameter : IsLeviPacketParameter (C₂) (α₂) :=
    ⟨Z₂.lowestType, Z₂.lowestWeight, Z₂.lowest.2.1, Z₂.levi_lambda⟩
  have h := hrel _ _ (D) (Q₁) (Q₂) (C₁) (C₂) (N) (α₂)
    (contentTransform_isRelativeLambdaAParabolic n μ hμ hc F hmono hodd hs) hparameter
  exact h.2 Z₂.inducing (correspondingLeviDatum_mem_packet Z₂)

end ClassicalFPP.SectionFour
