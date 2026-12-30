import AlgebraicFPP.QuaternionicCompactRoots
import AlgebraicFPP.CompactHighestIntegral

/-! Dominant compact weights for the quaternionic special linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

abbrev axes : Module.Basis (Fin n) ℂ D.h := Module.Basis.ofEquivFun C.q

theorem axes_apply (i j : Fin n) : C.q (C.axes i) j = if i = j then 1 else 0 := by
  rw [← Module.Basis.ofEquivFun_repr_apply]
  rw [Module.Basis.repr_self,Finsupp.single_apply]

theorem long_coroot_eq (i : Fin n) (α : D.h.root)
    (he : α.val.toLinear = weight C.q (axis i + axis i)) : D.coroot α = C.axes i := by
  obtain ⟨d,hd⟩ := C.traceCoordinates.coroot_line α he
  change ∀ j, C.q (D.coroot α) j = d * ((axis i + axis i) j : ℂ) at hd
  have hn : (α.val : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  rw [he,map_add,LinearMap.add_apply,C.axis_eval] at hn
  apply C.q.injective
  funext j
  rw [C.axes_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    linear_combination hn / 2
  · rw [hd,if_neg h]
    simp [axis,Pi.single_apply,h,Ne.symm h]

/-- Each coordinate vector is the coroot of a positive long root. -/
theorem long_coroot (i : Fin n) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧ D.coroot α = C.axes i := by
  obtain ⟨α,hα,he⟩ := C.long_root i
  exact ⟨α,hα,C.long_coroot_eq i α he⟩

theorem difference_coroot_eq {i j : Fin n} (h : i < j) (α : D.h.root)
    (he : α.val.toLinear = weight C.q (axis i - axis j)) : D.coroot α = C.axes i - C.axes j := by
  obtain ⟨d,hd⟩ := C.traceCoordinates.coroot_line α he
  change ∀ k, C.q (D.coroot α) k = d * ((axis i - axis j) k : ℂ) at hd
  have hn : (α.val : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  rw [he,map_sub,LinearMap.sub_apply,C.axis_eval,C.axis_eval,hd,hd] at hn
  simp [axis,Pi.single_apply,h.ne,h.ne.symm] at hn
  have h1 : d = 1 := by linear_combination hn / 2
  apply C.q.injective
  funext k
  rw [map_sub,Pi.sub_apply,C.axes_apply,C.axes_apply,hd,h1]
  simp [axis,Pi.single_apply,eq_comm,apply_ite Complex.ofReal]

theorem difference_coroot {i j : Fin n} (h : i < j) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧
      D.coroot α = C.axes i - C.axes j := by
  obtain ⟨α,hα,he⟩ := C.difference_root h
  exact ⟨α,hα,C.difference_coroot_eq h α he⟩

theorem weight_axes (x : Fin n → ℝ) (i : Fin n) :
    weight C.q x (C.axes i) = (x i : ℂ) := by
  rw [← C.axes.dualBasis_repr]
  exact realCoordinateWeightMap_coefficients C.axes.dualBasis x i

/-- A rational highest weight is a partition of length at most $n$.
The long compact coroots already give integrality, without a torus cover. -/
theorem highest_weight (hD : D.HasKillingNorm) {τ : CompactType A₀}
    {ν : Module.Dual ℂ D.h} (hν : D.IsHighestWeight τ ν) :
    ∃ μ : Fin n → ℕ, Antitone μ ∧ ν = weight C.q (row μ) := by
  have hcoord (i : Fin n) : ∃ k : ℕ, ν (C.axes i) = (k : ℂ) := by
    obtain ⟨α,hα,he⟩ := C.long_coroot i
    rw [← he]
    exact hν.coroot_nat hD α hα
  choose μ hμ using hcoord
  refine ⟨μ,?_,?_⟩
  · intro i j h
    rcases h.eq_or_lt with rfl|hij
    · exact le_rfl
    obtain ⟨α,hα,he⟩ := C.difference_coroot hij
    obtain ⟨a,ha⟩ := hν.coroot_nat hD α hα
    rw [he,map_sub,hμ,hμ,sub_eq_iff_eq_add] at ha
    have heq : μ i = a + μ j := by exact_mod_cast ha
    omega
  · apply C.axes.ext
    intro i
    rw [C.weight_axes,hμ]
    simp [row]

end Matrices
end TypeC
end ClassicalFPP.SectionNine
