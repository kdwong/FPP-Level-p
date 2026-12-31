import SharedGK.Modules.Basic
import AlgebraicFPP.LeviHighest
import ClassicalFPP.SectionFourPositiveCharacters

/-! A finite Cartan-stable subspace closed under positive roots has a
highest vector, even when the ambient parabolic module is infinite. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace PlaneRotation

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule

variable {g A : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] (H : PositiveCartan g)
    (p : LieSubalgebra ℂ g) (hh : H.h ≤ p)
    (hn : positiveRootSubalgebra H.h H.positiveElement ≤ p)
    [AddCommGroup A] [Module ℂ A]

include hn in
theorem highest (d : p →ₗ⁅ℂ⁆ End ℂ A) (Q : Submodule ℂ A)
    [FiniteDimensional ℂ Q] [Nontrivial Q]
    (hc : ∀ T, ∀ x ∈ Q, d (LieSubalgebra.inclusion hh T) x ∈ Q)
    (hr : ∀ (α : Dual ℂ H.h), 0 < (α H.positiveElement).re →
      ∀ X : p, X.val ∈ rootSpace H.h (α : H.h → ℂ) → ∀ x ∈ Q, d X x ∈ Q) :
    ∃ η : Dual ℂ H.h, ∃ w : A, w ≠ 0 ∧
        (∀ T, d (LieSubalgebra.inclusion hh T) w = η T • w) ∧
        ∀ x, d (LieSubalgebra.inclusion hn x) w = 0 := by
  let j := LieSubalgebra.inclusion hh
  let : LieRingModule H.h A := LieRingModule.compLieHom _ (d.comp j)
  let : LieModule ℂ H.h A := LieModule.compLieHom _ (d.comp j)
  let W : LieSubmodule ℂ H.h A := { Q with lie_mem := fun {T _} hv ↦ hc T _ hv }
  let _ : FiniteDimensional ℂ W := (inferInstance : FiniteDimensional ℂ Q)
  let _ : Nontrivial W := (inferInstance : Nontrivial Q)
  let a := H.positiveElement
  let S := toEnd ℂ H.h W a
  obtain ⟨z,hz,hmax⟩ := exists_maximal_real_eigenspace S
  let E : LieSubmodule ℂ H.h W :=
    { S.eigenspace z with
      lie_mem := fun {T v} hv ↦ by
        apply Module.End.mem_eigenspace_iff.mpr
        have he : ⁅a, v⁆ = z • v := Module.End.mem_eigenspace_iff.mp hv
        change ⁅a, ⁅T, v⁆⁆ = z • ⁅T, v⁆
        rw [leibniz_lie, trivial_lie_zero H.h H.h a T,zero_lie, zero_add, he, lie_smul] }
  let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hz
  let : Nonempty (LieModule.Weight ℂ H.h E) := by
    by_contra! h
    simpa only [iSup_of_empty, bot_ne_top] using LieModule.iSup_genWeightSpace_eq_top' ℂ H.h E
  let ν₀ : LieModule.Weight ℂ H.h E := Classical.choice inferInstance
  obtain ⟨v,hv,hν⟩ := LieModule.exists_forall_lie_eq_smul ℂ H.h E ν₀
  let w := v.val.val
  have hw : d (j a) w = z • w := congrArg (fun t : W ↦ t.val)
    (show S v.val = z • v.val from Module.End.mem_eigenspace_iff.mp v.property)
  refine ⟨ν₀.toLinear,w,fun h ↦ hv (Subtype.ext (Subtype.ext h)),
    fun T ↦ congrArg (fun t : E ↦ t.val.val) (hν T),?_⟩
  let K := (LinearMap.ker (d.toLinearMap.flip w)).map p.toSubmodule.subtype
  have hle : (positiveRootSubalgebra H.h a).toSubmodule ≤ K := by
    simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ iSup_le fun hα X hX ↦ ?_
    have hxpos : X ∈ positiveRootSubalgebra H.h a :=
      LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem hα hX)
    let Y : p := ⟨X, hn hxpos⟩
    refine ⟨Y,?_,rfl⟩
    have hy : ⁅j a,Y⁆ = α a • Y := Subtype.ext
      (IsKilling.lie_eq_smul_of_mem_rootSpace
        (show X ∈ rootSpace H.h (α : H.h → ℂ) from hX) a)
    let y : W := ⟨d Y w,hr α hα Y hX w v.val.property⟩
    have he : y ∈ S.eigenspace (α a + z) := by
      apply Module.End.mem_eigenspace_iff.mpr
      apply Subtype.ext
      change d (j a) (d Y w) = (α a + z) • d Y w
      have e := LinearMap.congr_fun (d.map_lie (j a) Y) w
      rw [hy,map_smul] at e
      change α a • d Y w = d (j a) (d Y w) - d Y (d (j a) w) at e
      rw [hw,map_smul] at e
      rw [add_smul, e,sub_add_cancel]
    have hlt : z.re < (α a + z).re := by rw [Complex.add_re]; exact lt_add_of_pos_left _ hα
    rw [hmax _ hlt,Submodule.mem_bot] at he
    exact congrArg (fun t : W ↦ t.val) he
  intro x
  obtain ⟨y,hy,he⟩ := hle x.property
  have eq : y = LieSubalgebra.inclusion hn x := Subtype.ext he
  rw [← eq]
  exact hy

#print axioms highest
end PlaneRotation
end ClassicalFPP.SectionSeven
