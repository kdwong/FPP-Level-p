import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveCompactAtoms

/-! Selection of a simple constituent of a finite-dimensional image. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {G U W V : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G U} {σ : Representation ℂ G W} {π : Representation ℂ G V}


theorem atom_in_image [Module.Finite ℂ U] (F : τ.IntertwiningMap π) (hF : F ≠ 0) :
    ∃ S : Subrepresentation π, IsIrreducible S.toRepresentation ∧
      S.toSubmodule ≤ LinearMap.range F.toLinearMap := by
  let D := LinearMap.range F.toLinearMap
  have hD : D ≠ ⊥ := fun h ↦ hF (IntertwiningMap.ext (LinearMap.range_eq_bot.mp h))
  let P (n : ℕ) := ∃ S : Subrepresentation π, S ≠ ⊥ ∧ S.toSubmodule ≤ D ∧
    finrank ℂ S.toSubmodule = n
  have hp : ∃ n, P n := by
    refine ⟨_,IntertwiningMap.range τ π F,fun h ↦ hD ?_,le_rfl,rfl⟩
    exact congrArg Subrepresentation.toSubmodule h
  obtain ⟨S,hS,hSD,he⟩ := Nat.find_spec hp
  refine ⟨S,(SectionFive.subrepresentation_irreducible_iff_isAtom π S).mpr ⟨hS,?_⟩,hSD⟩
  intro T hT
  by_contra hne
  let _ : Module.Finite ℂ D := Module.Finite.range F.toLinearMap
  let _ : Module.Finite ℂ S.toSubmodule := FiniteDimensional.of_injective
    (Submodule.inclusion hSD) (Submodule.inclusion_injective hSD)
  have hl : T.toSubmodule < S.toSubmodule := ⟨hT.le,fun h ↦ hT.not_ge h⟩
  have hmin := Nat.find_min' hp (show P (finrank ℂ T.toSubmodule) from
    ⟨T,hne,hl.le.trans hSD,rfl⟩)
  exact (Submodule.finrank_lt_finrank_of_lt hl).not_ge (he.symm ▸ hmin)

#print axioms atom_in_image
end ClassicalFPP.SectionFour.RealPlane
