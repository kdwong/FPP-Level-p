import AlgebraicFPP.RealCorootEvaluation

/-! Reality on coroots and the real span of the roots. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PositiveCartan
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (C : PositiveCartan L)

/-- A complex linear form on the Cartan subalgebra belongs to the real
span of the roots if it takes real values on the coroots. -/
theorem mem_rootSpan_of_coroots (μ : Module.Dual ℂ C.h)
    (hμ : ∀ a, (μ (C.rootSystem.coroot a)).im = 0) : μ ∈ C.rootSystem.rootSpan ℝ := by
  let f := Complex.reLm.comp
    ((μ.restrictScalars ℝ).comp (C.rootSystem.corootSpan ℝ).subtype)
  obtain ⟨x,hx⟩ := C.realRootSystem.toPerfPair.surjective f
  have he : x.val = μ := by
    apply LinearMap.ext_on (s := Set.range C.rootSystem.coroot) (by simp)
    rintro _ ⟨a,rfl⟩
    have := RootPairing.IsValuedIn.trans C.rootSystem ℝ ℤ
    have hc : (C.realRootSystem.toPerfPair x (C.realRootSystem.coroot a) : ℂ) =
        x.val (C.rootSystem.coroot a) :=
      C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ x (C.realRootSystem.coroot a)
    rw [← hc,hx]
    change ((μ (C.rootSystem.coroot a)).re : ℂ) = μ (C.rootSystem.coroot a)
    exact Complex.ext rfl (hμ a).symm
  exact he ▸ x.property

end ClassicalFPP.PositiveCartan
