import SharedGK.BottomLayer.LeftCorrespondence
import AlgebraicFPP.LeftEquivalence

/-! Independence of the selected constituent and its lowest types from the two realizations. -/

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

/-- A condition on the visible compact layer which is preserved by
inclusion can be imposed on a left realization if and only if it can
be imposed on a right realization of the same two modules. -/
theorem exists_left_layer_iff_right (Y : HC.{0} H) (W : HC.{0} J)
    (δ : CompactType A₀) (μ a ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ) (weights : WeightIdentities C Y W μ a ξ lam)
    (A : Submodule ℂ Y.obj.V → Prop) (hA : Monotone A) :
    (∃ (N : GK.{0} H) (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
       Mono k ∧ Epi p ∧ A (leftImageInQuotient C W.obj k p)) ↔
    (∃ (S : GK.{0} H) (i : S ⟶ (𝓡).obj W.obj) (q : S ⟶ Y.obj),
       Mono i ∧ Epi q ∧ A (imageInQuotient C W.obj i q)) := by
  obtain ⟨τ, hτ⟩ := weights.1
  have hδ : D.IsHighestWeight δ (ξ + C.noncompactShift) := weights.2.2.1 ▸ hw
  have hc := comparesBottomLayers C W.obj lam τ ξ δ weights.2.2.2.1 hτ hδ
  have h := ComparesBottomLayers.select C Y.obj W.obj δ hc ((HC.simple_iff Y).mp hs) ho
  constructor
  · rintro ⟨N, k, p, hk, hp, ha'⟩
    obtain ⟨S, i, q, hi, hq, hle⟩ := h.2 k p hk hp
    exact ⟨S, i, q, hi, hq, hA hle ha'⟩
  · rintro ⟨S, i, q, hi, hq, ha'⟩
    obtain ⟨N, k, p, hk, hp, he⟩ := h.1 i q hi hq
    exact ⟨N, k, p, hk, hp, he.symm ▸ ha'⟩

/-- With the prescribed ambient highest weight the same inducing module
satisfies either lowest-type correspondence. -/
theorem correspondsLeft_iff_corresponds (Y : HC.{0} H) (W : HC.{0} J)
    (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ) :
    CorrespondsLeft C Y W μ a ↔ Corresponds C Y W μ a :=
  correspondsLeft_iff_of_comparison C Y W δ μ a hs ho hw
    (fun lam τ ξ ↦ comparesBottomLayers C W.obj lam τ ξ δ)

/-- The two selected constituent assertions are equivalent, including
the uniqueness clauses and the simultaneous comparison of isotypic forms. -/
theorem selectedLeft_iff_selected (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ) :
    SelectedLeft C Y δ μ a ↔ Selected C Y δ μ a :=
  selectedLeft_iff_of_comparison C Y δ μ a hs ho hw
    (fun W lam τ ξ ↦ comparesBottomLayers C W.obj lam τ ξ δ)

end ClassicalFPP.ABPTV
