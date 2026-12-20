import ClassicalFPP.SectionFourCentralOrdinaryCompactSubspaces

/-! The positive nilradical of the real split grading is defined over the real form. -/

noncomputable section

open Complex LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private local instance :
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan.IsCartanSubalgebra :=
  (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).isCartan

/-- Conjugation with respect to the original real symplectic Lie algebra
preserves the positive nilradical of the actual ordinary parabolic. -/
theorem centralOriginalOrdinaryRadical_conjugation
    (x : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hx : x ∈ positiveRootSubalgebra
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading) :
    complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) x ∈
      positiveRootSubalgebra
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading := by
  let g := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
  let H : g := centralRegularComplexSplit s hs
  let T : Module.End ℂ g := centralOriginalOrdinaryGradingAction s hs
  let U := positiveRootSubalgebra
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading
  let c := complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ)
  have hH : c H = H := by
    change c ((1 : ℂ) ⊗ₜ[ℝ] centralRegularRealSplit s hs) = _
    simp only [c, H, centralRegularComplexSplit,
      complexificationConjugation_tmul, map_one]
  let W : Submodule ℂ g :=
    { carrier := {v | c v ∈ U.toSubmodule}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        change c (v + w) ∈ U.toSubmodule
        rw [map_add]
        exact U.toSubmodule.add_mem hv hw
      smul_mem' := by
        intro a v hv
        change c (a • v) ∈ U.toSubmodule
        rw [complexificationConjugation_smul]
        exact U.toSubmodule.smul_mem _ hv }
  have heig (z : ℂ) (hz : 0 < z.re) : T.eigenspace z ≤ W := by
    intro v hv
    change c v ∈ U.toSubmodule
    have hTv : ⁅H, v⁆ = z • v := Module.End.mem_eigenspace_iff.mp hv
    have hTc : ⁅H, c v⁆ = conj z • c v := by
      calc
        ⁅H, c v⁆ = ⁅c H, c v⁆ := by rw [hH]
        _ = c ⁅H, v⁆ := (c.map_lie H v).symm
        _ = conj z • c v := by rw [hTv, complexificationConjugation_smul]
    have hcV : c v ∈ T.eigenspace (conj z) :=
      Module.End.mem_eigenspace_iff.mpr hTc
    have hzr : 0 < (conj z).re := by simpa only [conj_re] using hz
    rw [centralOriginalOrdinaryRadical_eq_gradingPart
      s hs hpos μ hμ hlen hform]
    exact Submodule.mem_iSup_of_mem (conj z)
      (Submodule.mem_iSup_of_mem hzr hcV)
  have hU : U.toSubmodule ≤ W := by
    rw [centralOriginalOrdinaryRadical_eq_gradingPart
      s hs hpos μ hμ hlen hform]
    exact iSup_le fun z ↦ iSup_le fun hz ↦ heig z hz
  exact hU hx

end ClassicalFPP.SectionFour
