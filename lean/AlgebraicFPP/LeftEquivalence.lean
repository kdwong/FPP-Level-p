import SharedGK.BottomLayer.LeftSelection

/-! Independence of the lowest-type correspondence from the choice of derived functor. -/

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
/-- Enlarging the image of the compact layer preserves both directions
of the lowest-type correspondence. -/
theorem LowestCorrespondence.mono (Y : HC.{0} H) (W : HC.{0} J) {I I' : Submodule ℂ Y.obj.V}
    (h : LowestCorrespondence C Y W I) (hi : I ≤ I') : LowestCorrespondence C Y W I' := by
  refine ⟨?_, h.2⟩
  intro τ ξ hτ
  obtain ⟨σ, hw, hl, j, hj, hm⟩ := h.1 τ ξ hτ
  exact ⟨σ, hw, hl, j, hj, fun v ↦ hi (hm v)⟩

/-- The scalar and all the isometric embeddings can be retained when the
bottom layer is enlarged. -/
theorem SignatureInclusion.mono (Y : HC.{0} H) (W : HC.{0} J)
    {μ ξ : C.Weight} {I I' : Submodule ℂ Y.obj.V}
    (h : SignatureInclusion C Y W μ ξ I) (hi : I ≤ I') : SignatureInclusion C Y W μ ξ I' := by
  apply SignatureComparison.inclusion C Y W
  intro a b hform hlevi
  obtain ⟨c, hc, hτ⟩ := h a b hform hlevi
  refine ⟨c, hc, ?_⟩
  intro τ Δ ho ht hd
  obtain ⟨hσ, he⟩ := hτ τ Δ ho ht hd
  refine ⟨hσ, ?_⟩
  intro σ hw
  obtain ⟨e, hu, _⟩ := he σ hw
  exact ⟨e, fun v ↦ hi (hu v)⟩

/-- For a fixed simple ambient module and prescribed occurrence, the two
derived functors admit exactly the same inducing modules. -/
theorem correspondsLeft_iff_of_comparison (Y : HC.{0} H) (W : HC.{0} J)
    (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ)
    (hc : ∀ (lam : Module.Dual ℂ Q.C.h) (τ : LeviCompactType B) (ξ : C.Weight),
      HasLeviParameter C W.obj lam → IsLowestLevi C W.obj τ ξ →
      D.IsHighestWeight δ (ξ + C.noncompactShift) → ComparesBottomLayers C W.obj δ) :
    CorrespondsLeft C Y W μ a ↔ Corresponds C Y W μ a := by
  constructor
  · rintro ⟨hW, ξ, lam, N, k, p, hk, hp, weights, types⟩
    obtain ⟨τ, hτ⟩ := weights.1
    have hδ : D.IsHighestWeight δ (ξ + C.noncompactShift) := weights.2.2.1 ▸ hw
    have cmp := hc lam τ ξ weights.2.2.2.1 hτ hδ
    obtain ⟨S, i, q, hi, hq, hincl⟩ :=
      (ComparesBottomLayers.select C Y.obj W.obj δ cmp ((HC.simple_iff Y).mp hs) ho).2 k p hk hp
    exact ⟨hW, ξ, lam, S, i, q, hi, hq, weights, LowestCorrespondence.mono C Y W types hincl⟩
  · rintro ⟨hW, ξ, lam, S, i, q, hi, hq, weights, types⟩
    obtain ⟨τ, hτ⟩ := weights.1
    have hδ : D.IsHighestWeight δ (ξ + C.noncompactShift) := weights.2.2.1 ▸ hw
    have cmp := hc lam τ ξ weights.2.2.2.1 hτ hδ
    obtain ⟨N, k, p, hk, hp, he⟩ :=
      (ComparesBottomLayers.select C Y.obj W.obj δ cmp ((HC.simple_iff Y).mp hs) ho).1 i q hi hq
    exact ⟨hW, ξ, lam, N, k, p, hk, hp, weights, he.symm ▸ types⟩

/-- The entire assertion, including both uniqueness clauses and the common
normalization of all signatures, is invariant under comparison. -/
theorem selectedLeft_iff_of_comparison (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (ho : Y.obj.toJointRepresentation.ContainsType ((R).action δ.action))
    (hw : D.IsHighestWeight δ μ)
    (hc : ∀ (W : HC.{0} J) (lam : Module.Dual ℂ Q.C.h) (τ : LeviCompactType B) (ξ : C.Weight),
      HasLeviParameter C W.obj lam → IsLowestLevi C W.obj τ ξ →
      D.IsHighestWeight δ (ξ + C.noncompactShift) → ComparesBottomLayers C W.obj δ) :
    SelectedLeft C Y δ μ a ↔ Selected C Y δ μ a := by
  refine ⟨?_, fun h ↦ selectedLeft_of_comparison C Y δ μ a hs ho hw h hc⟩
  rintro ⟨W, hW, ξ, lam, N, k, p, hk, hp, weights, types, herm, sig, ui, us⟩
  obtain ⟨τ, hτ⟩ := weights.1
  have hδ : D.IsHighestWeight δ (ξ + C.noncompactShift) := weights.2.2.1 ▸ hw
  have cmp := hc W lam τ ξ weights.2.2.2.1 hτ hδ
  obtain ⟨S, i, q, hi, hq, hincl⟩ :=
    (ComparesBottomLayers.select C Y.obj W.obj δ cmp ((HC.simple_iff Y).mp hs) ho).2 k p hk hp
  refine ⟨W, hW, ξ, lam, S, i, q, ⟨hi, hq, weights, LowestCorrespondence.mono C Y W types hincl⟩,
    herm, SignatureInclusion.mono C Y W sig hincl, ?_, ?_⟩
  · intro W' h
    exact ui W' ((correspondsLeft_iff_of_comparison C Y W' δ μ a hs ho hw (hc W')).mpr h)
  · rintro U hu ⟨S', i', q', hi', hq'⟩ ht
    obtain ⟨N', k', p', hk', hp', _⟩ :=
      (ComparesBottomLayers.select C U W.obj δ cmp hu ht).1 i' q' hi' hq'
    exact us U hu ⟨N', k', p', hk', hp'⟩ ht

end ClassicalFPP.ABPTV
