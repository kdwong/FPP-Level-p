import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.SectionFourPositiveRootTrace

/-! The modular trace in coordinates adapted to a split Cartan. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour.RelativeNormalizedInductionData

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [IsKilling ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (R : RelativeNormalizedInductionData P L)

/-- The positive-root trace formula remains valid after simultaneous
conjugation of the nilradical and the Cartan element. The conjugacy
need only be an isomorphism of complex Lie algebras. -/
theorem trace_of_conjugate_positive_range
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (Y : h) (C : g ≃ₗ⁅ℂ⁆ g)
    (hrange : LinearMap.range (C.toLinearEquiv.toLinearMap.comp R.radicalEmbedding) =
      (positiveRootSubalgebra h Y).toSubmodule)
    (H : h) (X : R.parabolic) (hX : C X.val = H.val) :
    LinearMap.trace ℂ R.radical.V (R.radical.action X) =
      ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val Y).re), α.val H := by
  let U := positiveRootSubalgebra h Y
  let f := C.toLinearEquiv.toLinearMap.comp R.radicalEmbedding
  have hf : Function.Injective f := C.injective.comp R.radical_injective
  let e : R.radical.V ≃ₗ[ℂ] U :=
    (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hrange)
  let D := e.conj (R.radical.action X)
  have hD (u : U) : (D u : g) = ⁅H.val,u.val⁆ := by
    have he (v : R.radical.V) : (e v : g) = C (R.radicalEmbedding v) := rfl
    change (e (R.radical.action X (e.symm u)) : g) = _
    rw [he,R.radical_action,LieEquiv.map_lie,hX,← he,e.apply_symm_apply]
  exact (LinearMap.trace_conj' (R.radical.action X) e).symm.trans
    (positiveRoot_trace_eq_sum h Y H D hD)

end ClassicalFPP.SectionFour.RelativeNormalizedInductionData
