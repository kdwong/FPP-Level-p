import SharedGK.BottomLayer.LeftComparison
import SharedGK.Comparison.AmbientMiddle

/-! The normalized comparison from left to right cohomological induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "H" => ambient P ha
local notation "J" => levi Q hb
local notation "R" => ambientPresentation P ha
local notation "L" => leviPresentation Q hb
local notation "𝓛" => leftInduction Q ha hb Q.degree
local notation "𝓡" => rightInduction Q ha hb Q.degree

/-- The ambient comparison identifies the prescribed multiplicities. Its
restriction to the left compact layer is the right compact map, up to the
middle-degree comparison on the source. -/
theorem comparesBottomLayers (Z : GK.{0} J) (lam : Module.Dual ℂ Q.C.h)
    (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀)
    (hχ : HasLeviParameter C Z lam) (hτ : IsLowestLevi C Z τ ξ)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) : ComparesBottomLayers C Z δ :=
  comparesBottomLayers_of_ambient C
    (hasAmbientComparison Q ha hb C.ambientPoints C.leviPoints) Z lam τ ξ δ hχ hτ hδ

/-- For a specified right realization one can retain precisely its image
in the given simple quotient on passing to left derived induction. -/
theorem exists_left_image (Y : HC.{0} H) (W : HC.{0} J) (δ : CompactType A₀)
    (μ a ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h)
    {S : GK.{0} H} (i : S ⟶ (𝓡).obj W.obj) (q : S ⟶ Y.obj)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ) (h : RealizesLowestTypes C Y W μ a ξ lam i q) :
    ∃ (N : GK.{0} H) (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
      Mono k ∧ Epi p ∧ leftImageInQuotient C W.obj k p = imageInQuotient C W.obj i q := by
  obtain ⟨hi, hq, weights, _⟩ := h
  obtain ⟨τ, hτ⟩ := weights.1
  have hδ : D.IsHighestWeight δ (ξ + C.noncompactShift) := weights.2.2.1 ▸ hw
  have cmp := comparesBottomLayers C W.obj lam τ ξ δ weights.2.2.2.1 hτ hδ
  exact (ComparesBottomLayers.select C Y.obj W.obj δ cmp ((HC.simple_iff Y).mp hs) ho).1 i q hi hq

/-- The lowest-type correspondence and both signature inequalities for the
left derived functor in the notation of Theorem 2.3. -/
theorem selectedLeft_of_selected (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (h : Selected C Y δ μ a) :
    SelectedLeft C Y δ μ a :=
  selectedLeft_of_comparison C Y δ μ a hs hl.1 hw h
    (fun W lam τ ξ ↦ comparesBottomLayers C W.obj lam τ ξ δ)

end ClassicalFPP.ABPTV
