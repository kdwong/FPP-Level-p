import SharedGK.Modules.Basic
import ClassicalFPP.ClassicalGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedReductiveLieAlgebra

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

/-- The solvable radical of the compact Lie algebra is central. -/
theorem compact_hasCentralRadical : HasCentralRadical ℂ P.k := by
  let E := ℂ ⊗[ℝ] P.kReal
  let j := complexificationLieHom P.kReal.incl
  have hj : Function.Injective j :=
    injective_complexification_of_injective P.kReal.incl.toLinearMap Subtype.val_injective
  let e : E ≃ₗ⁅ℂ⁆ P.k := LieEquiv.ofInjective j hj
  let : HasCentralRadical ℂ E := hasCentralRadical_complexification_of_fixed_image
    P.theta P.isCartan P.kReal.incl Subtype.val_injective
    (fun x ↦ (mem_fixedLieSubalgebra P.theta _).mp x.property)
  let I := radical ℂ P.k
  let J := I.map e.symm.toLieHom
  let f : I →ₗ⁅ℂ⁆ J :=
    { toFun := fun x ↦ ⟨e.symm x, LieIdeal.mem_map (f := e.symm.toLieHom) x.property⟩
      map_add' := fun x y ↦ Subtype.ext (e.symm.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (e.symm.map_smul c x)
      map_lie' := fun {x y} ↦ Subtype.ext (e.symm.map_lie x y) }
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective e.symm.surjective y.property
    exact ⟨x, Subtype.ext hx⟩
  let : IsSolvable J := hf.lieAlgebra_isSolvable
  have hJ : J ≤ radical ℂ E := (LieIdeal.solvable_iff_le_radical ℂ E J).mp inferInstance
  apply hasCentralRadical_of_radical_le
  intro x hx
  have he : e.symm x ∈ radical ℂ E :=
    hJ (LieIdeal.mem_map (f := e.symm.toLieHom) hx)
  rw [radical_eq_center] at he
  refine (mem_maxTrivSubmodule ℂ P.k P.k x).mpr fun y ↦ e.symm.injective ?_
  change e.symm ⁅y, x⁆ = e.symm 0
  rw [e.symm.map_lie, map_zero]
  exact (mem_maxTrivSubmodule ℂ E E (e.symm x)).mp he (e.symm y)

end ClassicalFPP.CartanPair
