import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.FiniteSemisimpleCentralizer

/-! A coarsening of the imaginary compact grading is itself
the grading of a dominant real weight on the same compact Cartan. -/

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

omit [IsSemisimple ℝ g₀] in
private theorem nonnegative_zero (T : PositiveCartan 𝔤) :
    nonnegativeRootSubalgebra T.h (0 : T.h) = ⊤ := by
  apply top_unique
  change (⊤ : Submodule ℂ 𝔤) ≤ (nonnegativeRootSubalgebra T.h 0).toSubmodule
  have he := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ T.h 𝔤)
  simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at he
  rw [← he]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α ↦ le_iSup_of_le α.toLinear ?_
  refine le_iSup_of_le ?_ le_rfl
  simp

theorem include_project_imaginary (H : Q.C.h)
    (hr : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) :
    C.includeCompact (C.projectCompact H) = H := by
  obtain ⟨Y,hY⟩ := hr
  apply Subtype.ext
  rw [C.include_eq,C.project_eq,hY,LinearMap.baseChange_tmul,
    show P.theta.toLinearMap Y.val = Y.val from (mem_fixedLieSubalgebra P.theta _).mp Y.property,← two_smul ℂ,
    smul_smul,show (1 / 2 : ℂ) * 2 = 1 by norm_num,one_smul]

/-- The equality of the grading elements fixes the full Cartan,
including singular grades. -/
theorem dominant_grading (H : Q.C.h)
    (hr : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hre : ∀ α : Q.C.h.root, (α.1 H).im = 0)
    (had : ∀ α : Q.C.h.root, Q.C.rootBase.IsPos α → 0 ≤ (α.1 H).re)
    (hp : nonnegativeRootSubalgebra Q.C.h H ≠ ⊤) :
    ∃ b : C.Weight, C.Dominant (fun _ ↦ True) b ∧ b ≠ 0 ∧
      C.includeCompact (C.projectedParameterCompactGrading b) = H := by
  let f : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ (C.projectCompact H)).restrictScalars ℝ)
  obtain ⟨b,hb,hv⟩ := C.exists_realWeight_representing f
  have he (α : Q.C.h.root) : D.weightForm b (C.root α) = (α.1 H).re := by
    rw [D.symmetric.eq,hv _ (C.isRealWeight_root α)]
    change ((Q.C.rootSystem.root α) (C.includeCompact (C.projectCompact H))).re = _
    rw [C.include_project_imaginary H hr]
    rfl
  refine ⟨b,⟨hb,fun α _ hα ↦ by rw [he]; exact had α hα⟩,?_,?_⟩
  · intro h
    apply hp
    have hz : H = 0 := by
      apply (Module.evalEquiv ℂ Q.C.h).injective
      apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := Q.C.rootSystem))
      intro α
      change Q.C.rootSystem.root α H = Q.C.rootSystem.root α 0
      rw [map_zero]
      exact Complex.ext (by simpa [h] using (he α).symm) (hre α)
    rw [hz]
    exact nonnegative_zero Q.C
  apply (Module.evalEquiv ℂ Q.C.h).injective
  apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := Q.C.rootSystem))
  intro α
  change α.1 (C.includeCompact _) = α.1 H
  rw [C.projectedParameterCompactGrading_root,he]
  exact Complex.ext rfl (hre α).symm

end ClassicalFPP.BottomLayerCartan
