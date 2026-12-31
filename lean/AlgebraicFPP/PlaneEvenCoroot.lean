import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignedAxes
import ClassicalFPP.SectionSevenEvenTorus

/-! A change of orientation in the even row preserves its roots and coroots. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing


variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (E : Basis (Fin r ⊕ Fin b) ℂ V)


  (o : PlaneSigns r b 0 1)

theorem even_first {i j : Fin r} (hij : i < j) : o.top.flip i ≠ true :=
  fun h ↦ by have e := (o.top.terminal i h).2; omega

theorem dual_left (i : Fin r) :
    (signedAxes E o).dualBasis (.inl i) = if o.top.flip i then - E.dualBasis (.inl i)
      else E.dualBasis (.inl i) := by
  rw [signedAxes_dual]
  apply LinearMap.ext
  intro v
  rw [PlaneSigns.apply]
  cases e : o.top.flip i <;> simp [PlaneSigns.units,RowSigns.unit,e,Units.smul_def]

theorem signed_prop {γ : Dual ℂ V} {Y : V} {c : ℂ}
    (hc : ∀ k, E.dualBasis k Y = c * E.dualBasis.repr γ k)
    (k : Fin r ⊕ Fin b) :
    (signedAxes E o).dualBasis k Y = c * (signedAxes E o).dualBasis.repr γ k := by
  rw [signedAxes_dual,PlaneSigns.apply,PlaneSigns.repr,hc]
  have eq : o.units k = if axisFlips o k then -1 else 1 := by cases k <;> rfl
  rw [eq]
  split <;> simp [Units.smul_def]

theorem pair_root {i j : Fin r} (hij : i < j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (signedAxes E o).dualBasis (.inl i) - (s:ℂ) • (signedAxes E o).dualBasis (.inl j) ∈
      compactRowCoordinateRoots (Fin 0) (fun k ↦ E.dualBasis (.inl k)) := by
  constructor
  · intro hz
    have e := DFunLike.congr_fun hz (signedAxes E o (.inl i))
    simp [hij.ne,hij.ne'] at e
  refine .inr ⟨i,j,hij.ne,?_⟩
  rw [dual_left,dual_left,if_neg (even_first o hij)]
  rcases hs with rfl|rfl <;> cases hf : o.top.flip j <;> simp

theorem pair_coroot {I : Type} [Fintype I] [DecidableEq I] (e : Basis I ℂ V)
    {i j : I} (hne : i ≠ j) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {Y : V} {γ : Dual ℂ V} (hγ : γ = e.dualBasis i - (s:ℂ) • e.dualBasis j)
    (hn : γ Y = 2) (hc : ∃ c : ℂ, ∀ k, e.dualBasis k Y = c * e.dualBasis.repr γ k) :
    Y = e i - (s:ℂ) • e j := by
  obtain ⟨c,hc⟩ := hc
  subst γ
  have h : c = 1 := by
    rcases hs with rfl | rfl <;>
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,hc,map_sub,map_smul,
        Basis.repr_self,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_apply,
        hne,hne.symm,↓reduceIte,smul_eq_mul,Int.cast_neg,Int.cast_one] at hn <;>
      linear_combination hn / 2
  apply e.repr.injective
  ext k
  rw [←e.dualBasis_apply,hc,h,one_mul]
  simp [Finsupp.single_apply,eq_comm]

end ClassicalFPP.SectionSeven
