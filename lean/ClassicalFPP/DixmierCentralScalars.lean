import SharedGK.Modules.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section

open Cardinal

namespace ClassicalFPP

private def divisionRingCenter (E : Type*) [DivisionRing E] : Subfield E where
  __ := Subring.center E
  inv_mem' x hx := Subring.mem_center_iff.mpr fun y ↦
    ((show Commute y x from Subring.mem_center_iff.mp hx y).inv_right₀).eq

/-- Over the complex numbers, a central endomorphism of a simple module
of at most countable complex dimension is scalar. -/
theorem centralEnd_scalar_of_countableRank {A : Type a} {V : Type u}
    [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] [SMulCommClass A ℂ V] [IsSimpleModule A V]
    (hV : Module.rank ℂ V ≤ ℵ₀) (f : Subalgebra.center ℂ (Module.End A V)) :
    ∃ c : ℂ, ∀ v : V, f.val v = c • v := by
  classical
  let E := Module.End A V
  let _ : DivisionRing E := Module.End.instDivisionRing
  let S := divisionRingCenter E
  let Z := Subalgebra.center ℂ E
  let _ : Field Z :=
    { __ := (inferInstance : CommRing Z)
      __ := (inferInstance : DivisionRing S) }
  let _ : Algebra ℂ Z := Subalgebra.algebra Z
  let _ : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e : Z →ₗ[ℂ] V :=
    { toFun := fun x ↦ x.val v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    change x.val v = 0 at hx
    by_contra h
    have hn : x.val ≠ 0 := fun h₀ ↦ h ((Submodule.mem_bot ℂ).mpr (Subtype.ext h₀))
    exact hv (LinearMap.injective_of_ne_zero hn (hx.trans (x.val.map_zero).symm))
  have hZ : Module.rank ℂ Z ≤ ℵ₀ := (LinearMap.rank_le_of_injective e he).trans hV
  have hc : ℵ₀ < Cardinal.mk ℂ :=
    (Cardinal.aleph0_lt_mk (α := ℝ)).trans_le (Cardinal.mk_le_of_injective Complex.ofReal_injective)
  let _ : Algebra.IsIntegral ℂ Z := ⟨fun z ↦ by
    apply isAlgebraic_iff_isIntegral.mp
    by_contra hz
    have hl : Cardinal.lift.{u} (Cardinal.mk ℂ) ≤ Module.rank ℂ Z := by
      simpa only [Cardinal.lift_uzero] using
        (Transcendental.linearIndependent_sub_inv hz).cardinal_lift_le_rank
    exact hc.not_ge (by simpa only [Cardinal.lift_le_aleph0] using hl.trans hZ)⟩
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := Z)).2 f
  exact ⟨c, fun w ↦ (congrArg (fun z : Z ↦ z.val w) hc).symm⟩

end ClassicalFPP
