import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionPair
import AlgebraicFPP.RealInducedSymmetry
import AlgebraicFPP.RealBalancedLength

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
namespace SectionNine
open Rows
variable {K A g l : Type} [Group K] [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {H : HarishChandraPair K g} {S : GKCoordinates A l}
  (R : S.Presentation) (C : ReflectionPair H R.pair)
  (X : HC.{0} H) (Z : HC.{0} R.pair)
  (f : Representation.IntertwiningMap (Z.obj.compactAction.comp C.i) X.obj.compactAction)
  (he : Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction C.cosets.r v)))
  (hl : ∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (C.p x) (f v))

include he hl in
/-- The determinant intertwines an induced module with itself. -/
theorem reflection_equivalence :
    ∃ T : Twisted C.cosets.det Z.obj.compactAction Z.obj.compactAction,
      ∀ x v, T.e (Z.obj.lieAction x v) = Z.obj.lieAction x (T.e v) := by
  refine induced_determinant_symmetry R Z C.cosets.det C.cosets.signs C.cosets.r
    C.cosets.square C.cosets.negative f.toLinearMap he ?_ ?_
  · intro k hk v hv
    obtain ⟨b,rfl⟩ := C.cosets.kernel k hk
    have h : f (Z.obj.compactAction (C.i b) v) = X.obj.compactAction b (f v) :=
      LinearMap.congr_fun (f.isIntertwining' b) v
    change f v = 0 at hv
    exact h.trans (by rw [hv,map_zero])
  · intro x v hv
    change f v = 0 at hv
    exact (hl x v).trans (by rw [hv,map_zero])

include he hl in
/-- Equality of the two residual multisets forces the ambient dimension
to be twice the first column length. In particular, the induced case
cannot occur in odd dimension. -/
theorem parity_of_reflection {N : ℕ} {μ : Fin N → ℕ} (hm : Admissible N μ)
    (u : Fin (N - column μ 2) → ℝ)
    (huniq : ∀ T : Twisted C.cosets.det Z.obj.compactAction Z.obj.compactAction,
      (∀ x v, T.e (Z.obj.lieAction x v) = Z.obj.lieAction x (T.e v)) →
      residualExponents μ u 0 = residualExponents μ u 1) :
    2 * column μ 1 = N ∧ residualExponents μ u 0 = residualExponents μ u 1 := by
  obtain ⟨T,hT⟩ := reflection_equivalence R C X Z f he hl
  have h := huniq T hT
  refine ⟨(balanced_iff_twice_column hm).mp ?_,h⟩
  have hc := congrArg Multiset.card h
  simp only [residualExponents,Multiset.card_map] at hc
  rw [← realDegrees_even hm,← realDegrees_odd hm]
  exact hc

end SectionNine
end ClassicalFPP
