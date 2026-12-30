import AlgebraicFPP.ChamberRigidity
import AlgebraicFPP.Symplectic.RegularCartan

/-! A centre-preserving automorphism fixing a regular Cartan element
fixes its whole centralizer. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace ClassicalFPP.InnerConjugacy
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

theorem positive_regular : C.positiveElement.val ∈ regularSet C.h := by
  refine ⟨C.positiveElement,fun a h ↦ C.regular a ?_,rfl⟩
  rw [h,Complex.zero_re]

theorem centralizer_pointwise (f : g ≃ₗ⁅ℂ⁆ g) (hf : FixesCenter f)
    {H : g} (hc : C.positiveElement.val = H) (he : f H = H)
    (X : g) (hx : ⁅H,X⁆ = 0) : f X = X := by
  subst H
  have hreg := positive_regular C
  have hmap : C.h.map f.toLieHom = C.h := by
    ext Y
    rw [LieSubalgebra.mem_map,regular_centralizer C.h hreg]
    constructor
    · rintro ⟨Z,hz,rfl⟩
      have h := (regular_centralizer C.h hreg Z).mp hz
      exact (congrArg (fun z ↦ ⁅z,f Z⁆) he.symm).trans
        ((f.map_lie _ _).symm.trans (by rw [h,map_zero]))
    · intro h
      refine ⟨f.symm Y,(regular_centralizer C.h hreg _).mpr ?_,f.apply_symm_apply Y⟩
      apply f.injective
      change f ⁅C.positiveElement.val,f.symm Y⁆ = f 0
      rw [LieEquiv.map_lie,he,f.apply_symm_apply,h,map_zero]
  have ha : f.ofSubalgebras C.h C.h hmap C.positiveElement = C.positiveElement := Subtype.ext he
  let c : PositiveCartan.ChamberConjugacy C C :=
    ⟨f,hmap,fun _ ↦ by rw [ha],hf⟩
  exact c.cartan_eq_self ⟨X,(regular_centralizer C.h hreg X).mpr hx⟩

end ClassicalFPP.InnerConjugacy
