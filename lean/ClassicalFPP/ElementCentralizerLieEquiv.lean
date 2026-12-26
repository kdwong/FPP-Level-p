import ClassicalFPP.OrdinaryComparisonGeometry

/-! Transport of the centralizer of a specified Lie algebra element. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.OrdinaryInduction.SRV

variable {g h : Type*} [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]

/-- A Lie equivalence identifies the centralizer of an element with the
centralizer of its image, using the restriction of that same equivalence. -/
def elementCentralizerEquiv (e : g ≃ₗ⁅ℂ⁆ h) (x : g) :
    elementCentralizer x ≃ₗ⁅ℂ⁆ elementCentralizer (e x) := by
  apply LieEquiv.ofSubalgebras _ _ e
  ext y
  simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule]
  change ⁅x, e.symm y⁆ = 0 ↔ ⁅e x, y⁆ = 0
  have he : e ⁅x, e.symm y⁆ = ⁅e x, y⁆ := by rw [e.map_lie, e.apply_symm_apply]
  constructor
  · intro hy
    rw [← he, hy, map_zero]
  · intro hy
    exact e.injective (he.trans (hy.trans (map_zero e).symm))

theorem elementCentralizerEquiv_apply (e : g ≃ₗ⁅ℂ⁆ h) (x : g)
    (y : elementCentralizer x) : (elementCentralizerEquiv e x y).val = e y.val := rfl

end ClassicalFPP.OrdinaryInduction.SRV
