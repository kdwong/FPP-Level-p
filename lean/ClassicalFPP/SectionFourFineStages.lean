import ClassicalFPP.SectionFourFineCoordinates

/-! The fine correspondent and induction in stages. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem restore_weight {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (B : Module.Basis (Fin n) ℂ W) (ξ ρ : W) (c : Fin n → ℝ) (d : RealFineSupport)
    (hf : d.FineCharacter c (B.repr ξ) (B.repr ρ)) (hn : ∀ z ∈ d.lines, 0 ≤ z.2) :
    d.compact = Finset.univ.val.map c ∧
      (∀ z ∈ d.lines, z.2 ∈ coordinateAbsoluteRealSpectrum B (ξ + ρ)) ∧
      d.blocks = (Finset.univ.filter fun i ↦ c i ≠ 0).val.map
        (fun i ↦ (|c i|, |(B.repr (ξ + ρ) i).re|)) := by
  simpa only [coordinateAbsoluteRealSpectrum, map_add, Finsupp.add_apply] using d.restored hf hn

namespace SymplecticParameterLaws

variable {paramRel : SymplecticParameterRelation} (srv : SymplecticParameterLaws paramRel)
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction (originalSymplecticCartanPair n) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData n).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : Theorem23Statement (originalSymplecticCartanPair n))

local notation "B" => originalNativeFullWeightBasis n
local notation "c" => signedContent μ
local notation "fine" hc => originalContentBottomLayerInput n μ hμ hc X δ hX hδ hw

include srv in
theorem character
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hr : ∀ i, ((B).repr Λ i).im = 0) :
    ∃ d, paramRel n X.toGKModule d ∧ d.compact = Finset.univ.val.map c ∧
      (∀ l ∈ d.lines, 0 ≤ l.2 ∧ l.2 ∈ Set.range fun i ↦ |((B).repr Λ i).re|) ∧
      HasRestoredCoordinates μ hμ X δ hX hδ hw h23 d := by
  have H := srv.1 n μ hμ V X δ hX hδ hw ((compactParameter_iff_signedContent μ hμ c).mpr rfl)
    Λ hχ hr
  dsimp only at H
  by_cases hc : c ≠ 0
  · rw [dif_pos hc] at H
    let C := originalContentBottomLayerCartan n μ hμ hc
    let I : BottomLayerInput C X := fine hc
    let Z := I.selectedLevi h23
    obtain ⟨d, hd, hn, hf⟩ := H Z
    obtain ⟨hcpt, hl, hb⟩ := restore_weight B Z.parameter
      (originalContentParabolic n μ hμ hc).rhoU c d hf hn
    have hs := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hc C X hX
      I.weight I.lambdaA Z Λ hχ hr).2
    have hspec (l) (h : l ∈ d.lines) : l.2 ∈ coordinateAbsoluteRealSpectrum B Λ := by
      exact hs ▸ hl l h
    refine ⟨d, hd, hcpt, fun l h ↦ ⟨hn l h, ?_⟩, ?_⟩
    · obtain ⟨i, _, he⟩ := Multiset.mem_map.mp (hspec l h)
      exact ⟨i, he⟩
    unfold HasRestoredCoordinates
    rw [dif_pos hc]
    exact hb
  rw [dif_neg hc] at H
  obtain ⟨d, hd, hn, hf⟩ := H
  obtain ⟨hcpt, hl, hb⟩ := d.restored hf hn
  refine ⟨d, hd, hcpt, fun l h ↦ ⟨hn l h, ?_⟩, ?_⟩
  · obtain ⟨i, _, he⟩ := Multiset.mem_map.mp (hl l h)
    exact ⟨i, by simpa using he⟩
  unfold HasRestoredCoordinates
  rw [dif_neg hc]
  simpa [not_ne_iff.mp hc] using hb

include srv in
theorem stages (hp : Theorem23PacketStagesStatement (originalSymplecticCartanPair n))
    (d : RealFineSupport) (hd : paramRel n X.toGKModule d) :
    CompatibleSymplecticRestriction μ hμ X δ hX hδ hw h23 paramRel d := by
  intro F hm ho hs
  dsimp only
  intro S
  have hc : c ≠ 0 := by
    intro he
    apply hs
    funext i
    have hh := ho 0
    rw [neg_zero] at hh
    simp only [Function.comp_apply, he, Pi.zero_apply]
    linarith
  let Z := (fine hc).selectedLevi h23
  let W := (contentTransformBottomLayerInput n μ hμ F hm ho hs X δ hX hδ hw).selectedLevi h23
  have hz := contentTransform_selected_relative_compatibility n μ hμ hc F hm ho hs
    hp δ hX hδ hw Z W
  obtain ⟨d₁, d₂, hsplit, he⟩ := srv.2.1 n μ hμ hc V X Z d hX
    ((compactParameter_iff_signedContent μ hμ c).mpr rfl) hd F hm ho hs W.inducing
    W.harishChandra W.irreducible hz S
  have hz : F 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    linarith
  rw [d.restrict_of_product hsplit hz (zeroContentProductAxes_nonzero _)
    (fun i ↦ congrFun (zeroContentProductAxes_zero_grading (F ∘ c)) i)]
  exact he

include srv in
theorem dual (n : ℕ) (Y : GKModule.{0} (originalSymplecticCartanPair n).pairCoordinates)
    (d : RealFineSupport) (h : paramRel n Y d) :
    paramRel n ((centralDualFunctor n).obj Y) d.dual := srv.2.2 n Y d h

end SymplecticParameterLaws
end ClassicalFPP.SectionFour
