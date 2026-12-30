import AlgebraicFPP.CompactPointSurjection
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A compact realization with faithful evaluation on regular functions. -/
noncomputable section
open WithConv
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2400

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)

private theorem embedding_of_faithful {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] (p : G →* WithConv (A →ₐ[ℝ] ℝ))
    (hi : Function.Injective p) (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a) :
    Topology.IsEmbedding (fun k : G ↦ fun a : A ↦ (p k).ofConv a) := by
  refine (Continuous.isClosedEmbedding (continuous_pi hc) ?_).isEmbedding
  intro k l h
  exact hi (WithConv.ext (AlgHom.ext fun a ↦ congrFun h a))

include K in
/-- Quotienting by the kernel of evaluation preserves compactness,
continuity of all regular functions and separation of the coordinate ring. -/
theorem exists_faithful : ∃ L : CompactRealization A, Function.Injective L.point := by
  let p := QuotientGroup.kerLift K.point
  have hi : Function.Injective p := QuotientGroup.kerLift_injective K.point
  have hc (a : A) : Continuous fun k ↦ (p k).ofConv a := by
    apply (QuotientGroup.isQuotientMap_mk K.point.ker).continuous_iff.mpr
    exact K.continuous_real_point a
  letI : T2Space (K.K ⧸ K.point.ker) := (embedding_of_faithful p hi hc).t2Space
  refine ⟨{ K := K.K ⧸ K.point.ker, point := p, separating := ?_, regular := ?_ }, hi⟩
  · intro a b h
    exact K.separating a b fun k ↦ h (QuotientGroup.mk k)
  intro a
  apply (QuotientGroup.isQuotientMap_mk K.point.ker).continuous_iff.mpr
  exact K.regular a

theorem evaluation_embedding (hi : Function.Injective K.point) :
    Topology.IsEmbedding (fun k : K.K ↦ fun a : A ↦ (K.point k).ofConv a) :=
  embedding_of_faithful K.point hi K.continuous_real_point

end ClassicalFPP.ABPTV.CompactRealization
