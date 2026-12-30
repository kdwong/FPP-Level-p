import AlgebraicFPP.NormalizerCharacter

/-! Independently of the chamber, normalized Harish-Chandra evaluation
on a fixed Cartan subalgebra gives the same character. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PositiveCartan

/-- Any two positive systems on the same Cartan give the same normalized
central character at each weight. -/
theorem centralCharacter_independent
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H H' : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (hreg' : ∀ α : h.root, (α.1 H').re ≠ 0) (x : Module.Dual ℂ h) :
    (PositiveCartan.mk h H hreg).centralCharacter x =
      (PositiveCartan.mk h H' hreg').centralCharacter x := by
  let C : PositiveCartan g := ⟨h,H,hreg⟩
  let J : PositiveCartan g := ⟨h,H',hreg'⟩
  obtain ⟨c⟩ := C.chamber_conjugacy J
  let y : Module.Dual ℂ C.h := x.comp c.hEquiv.toLinearEquiv.toLinearMap
  have he : c.dual y = x := by
    apply LinearMap.ext
    intro u
    change x (c.hEquiv (c.hEquiv.symm u)) = x u
    rw [c.hEquiv.apply_symm_apply]
  calc
    C.centralCharacter x =
        (C.centralCharacter x).comp (envelopingCenterMapOfLieEquiv c.f) := by
      apply AlgHom.ext
      intro z
      rw [AlgHom.comp_apply,c.center]
    _ = C.centralCharacter y := C.normalizer_character c.f c.cartan x
    _ = J.centralCharacter (c.dual y) := (c.centralCharacter y).symm
    _ = J.centralCharacter x := by rw [he]

end ClassicalFPP.PositiveCartan
