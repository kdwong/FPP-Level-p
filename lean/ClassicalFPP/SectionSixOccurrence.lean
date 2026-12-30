import ClassicalFPP.SectionSixPairSubquotient
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.CompactHopfIntegral

/-! The lowest type in the inducing representation. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations
variable {A g₀ K V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] [AddCommGroup V] [Module ℂ V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)

variable [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
include hsep in
/-- Compact semisimplicity lifts a nonzero map into a selected
constituent to a nonzero compact map into the standard module. -/
theorem occurs_in_source
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (δ : CompactType A) {S J : Representations.{0} P}
    (hs : Representations.IsSubquotient J S) (ho : δ.Occurs J.coaction) :
    Occurs ((pointRepresentation δ.action).comp κ) ((pointRepresentation S.coaction).comp κ) := by
  obtain ⟨M, i, q, hi, hq⟩ := hs
  let _ := δ.action
  let _ := S.coaction
  let _ := M.coaction
  let _ := J.coaction
  have hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A) :=
    CompactHecke.isLinearlyReductive_of_compactPoints κ hc hsep
  obtain ⟨f, hf⟩ := ho
  obtain ⟨a, ha⟩ := postcompose_surjective hr (toComoduleHom (morphism_intertwines q)) hq f
  let b := (toComoduleHom (morphism_intertwines i)).comp a
  apply (compactType_occurs_iff_point_occurs κ hsep δ _).mp
  refine ⟨b, fun h ↦ hf ?_⟩
  apply LinearMap.ext
  intro t
  have hz : a t = 0 := hi ((LinearMap.congr_fun h t).trans (map_zero (linearMap i)).symm)
  have he : linearMap q (a t) = f t := DFunLike.congr_fun ha t
  exact he.symm.trans (by rw [hz, map_zero, LinearMap.zero_apply])

end ClassicalFPP.SectionSix
