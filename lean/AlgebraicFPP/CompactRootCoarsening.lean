import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.LeviChamberHalfSum

/-! A nonzero element of the compact Cartan that is real on the
restricted roots and does not reverse the sign of any grade gives a
dominant parameter. Its associated grading is the given element. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀


theorem compact_coarsening (T : D.h) (hne : T ≠ 0)
    (hr : ∀ α : Q.C.h.root, (C.root α T).im = 0)
    (hs : ∀ α : Q.C.h.root, 0 ≤ (C.root α C.compactGrading).re → 0 ≤ (C.root α T).re) :
    ∃ b : C.Weight, C.Dominant (fun _ ↦ True) b ∧ b ≠ 0 ∧
      C.projectedParameterCompactGrading b = T := by
  let f : C.Weight →ₗ[ℝ] ℝ := Complex.reLm.comp ((LinearMap.applyₗ T).restrictScalars ℝ)
  obtain ⟨b,hb,hv⟩ := C.exists_realWeight_representing f
  have he (α : Q.C.h.root) : D.weightForm b (C.root α) = (C.root α T).re := by
    rw [D.symmetric.eq,hv _ (C.isRealWeight_root α)] <;> rfl
  have hinj : Function.Injective C.includeCompact :=
    Function.LeftInverse.injective (show Function.LeftInverse C.projectCompact C.includeCompact
      from C.projectCompact_include)
  have heq : C.projectedParameterCompactGrading b = T := by
    apply hinj
    apply (Module.evalEquiv ℂ Q.C.h).injective
    apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := Q.C.rootSystem))
    intro α
    change α.1 (C.includeCompact _) = C.root α T
    rw [C.projectedParameterCompactGrading_root,he]
    exact Complex.ext rfl (hr α).symm
  refine ⟨b,⟨hb,?_⟩,?_,heq⟩
  · intro α _ hα
    rw [he]
    apply hs
    change 0 ≤ (α.1 (C.includeCompact C.compactGrading)).re
    rw [C.grading_eq]
    exact Q.adapted α hα
  intro hz
  apply hne
  apply hinj
  rw [map_zero,← heq]
  apply (Module.evalEquiv ℂ Q.C.h).injective
  apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := Q.C.rootSystem))
  intro α
  change α.1 (C.includeCompact _) = α.1 0
  rw [C.projectedParameterCompactGrading_root,hz]
  simp

end ClassicalFPP.BottomLayerCartan
