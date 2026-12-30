import AlgebraicFPP.CompactHighestIntegral
import AlgebraicFPP.CompactTorusLattice
import ClassicalFPP.SectionEightCompactRho
import ClassicalFPP.SectionEightWeights

/-! The two compact weight lattices for the quaternionic orthogonal groups. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)

/-- The diagonal coordinate vectors in the Cartan subalgebra. -/
abbrev axes : Module.Basis (Fin n) ℂ D.h := Module.Basis.ofEquivFun C.coords

theorem basis_axes (i j : Fin n) :
    C.basis i (C.axes j) = if j = i then 1 else 0 := by
  change C.axes.dualBasis i (C.axes j) = _
  rw [Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem coroot_axes {i j : Fin n} (h : i < j) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧
      D.coroot α = C.axes i - C.axes j := by
  obtain ⟨α,he⟩ := C.compact_difference h.ne
  refine ⟨α,?_,?_⟩
  · change 0 < ((α.val : Module.Dual ℂ D.h) D.positiveElement).re
    rw [he,LinearMap.sub_apply,C.basis_apply,C.basis_apply,Complex.sub_re,sub_pos]
    exact C.order h
  · apply C.coords.injective
    ext k : 1
    rw [← C.basis_apply,← C.basis_apply,map_sub,C.basis_axes,C.basis_axes]
    exact C.coroot_of_difference α h.ne he k

theorem weight_axes (m : Fin n → ℤ) (i : Fin n) :
    C.weight m (C.axes i) = (m i : ℂ) / 2 := by
  rw [← C.axes.dualBasis_repr]
  change C.basis.repr (realCoordinateWeightMap C.basis (fun k ↦ (m k : ℝ) / 2)) i = _
  rw [realCoordinateWeightMap_coefficients]
  push_cast <;> rfl

/-- The twice-integral coordinates of a highest weight are weakly
decreasing and have a common parity. The only torus needed is the
one whose differentials are twice the diagonal coordinate vectors. -/
theorem highest_weight (T : CompactTorusMap D C.axes 2) (hD : D.HasKillingNorm)
    {μ : CompactType A} {ν : Module.Dual ℂ D.h} (hμ : D.IsHighestWeight μ ν) :
    ∃ m : Fin n → ℤ, Antitone m ∧ (∀ i j, m i % 2 = m j % 2) ∧ ν = C.weight m := by
  obtain ⟨m,hm⟩ := T.integral hμ
  have diff (i j : Fin n) (hij : i < j) : ∃ a : ℕ, m i - m j = 2 * (a : ℤ) := by
    obtain ⟨α,hα,hc⟩ := C.coroot_axes hij
    obtain ⟨a,ha⟩ := hμ.coroot_nat hD α hα
    rw [hc,map_sub] at ha
    have h : (m i : ℂ) - (m j : ℂ) = 2 * (a : ℂ) := by
      rw [← hm,← hm,← ha,mul_sub]
    exact ⟨a,by exact_mod_cast h⟩
  refine ⟨m,?_,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    obtain ⟨a,ha⟩ := diff i j h
    omega
  · intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · obtain ⟨a,ha⟩ := diff i j h
      omega
    · rfl
    · obtain ⟨a,ha⟩ := diff j i h
      omega
  · apply C.axes.ext
    intro i
    rw [C.weight_axes,eq_div_iff (by norm_num : (2 : ℂ) ≠ 0),mul_comm]
    exact hm i

end ClassicalFPP.SectionEight.StarCoordinates
