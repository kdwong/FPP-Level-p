import ClassicalFPP.SimpleViolation

/-! A criterion for failure of a simple-coroot inequality, independent of
the positive system used to express the infinitesimal character. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace OrthogonalSpectrum
open private ClassicalFPP.pairing_weyl from ClassicalFPP.DominantCharacter

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (G : PositiveCartan (ℂ ⊗[ℝ] g))

/-- At a parameter in the fundamental parallelepiped the roots whose
coroot values have absolute real part at most one span the weight space.
Indeed they contain the transported simple system. -/
theorem linear_form_vanishes (Λ : G.DominantRealParameter) (x : Dual ℂ G.h)
    (hc : G.centralCharacter x = G.centralCharacter Λ.val.val) (hin : Λ.InFPP)
    (f : Dual ℂ (Dual ℂ G.h))
    (hf : ∀ α, |(G.rootSystem.coroot' α x).re| ≤ 1 → f (G.rootSystem.root α) = 0) :
    f = 0 := by
  obtain ⟨w, hw⟩ := (G.centralCharacter_eq_iff _ _).mp hc
  let W := w.val.weightEquiv G.rootSystem G.rootSystem
  have h : f.comp W.toLinearMap = 0 := by
    apply G.rootBase.toWeightBasis.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.zero_apply, G.rootBase.toWeightBasis_apply]
    have hw' : W (G.rootSystem.root i.val) =
        G.rootSystem.root (G.rootSystem.weylGroupToPerm w i.val) :=
      G.rootSystem.weylGroup_apply_root w i.val
    change f (W (G.rootSystem.root i.val)) = 0
    rw [hw']
    apply hf
    have pair : G.rootSystem.coroot' i.val Λ.val.val = (Λ.pairCoroot i.val : ℂ) := by
      let _ := RootPairing.IsValuedIn.trans G.rootSystem ℝ ℤ
      exact (G.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ Λ.val
        (G.realRootSystem.coroot i.val)).symm
    rw [hw, ClassicalFPP.pairing_weyl, pair, Complex.ofReal_re,
      abs_of_nonneg (Λ.property i.val i.property)]
    exact hin i.val i.property
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := W.surjective y
  exact LinearMap.congr_fun h z

end OrthogonalSpectrum
end ClassicalFPP
