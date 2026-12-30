import ClassicalFPP.SectionNineMatrixWeights

/-! The compact roots of the quaternionic special linear group. -/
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

/-- In the symplectic fixed algebra the compact projection of every
off-diagonal matrix unit is nonzero, also on the long root lines. -/
theorem compact_unit_root {i j : J} (hij : i ≠ j)
    (hp : 0 < ((C.coord i - C.coord j) D.positiveElement).re) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧ α.val.toLinear = C.coord i - C.coord j := by
  obtain ⟨X,hX⟩ := C.units i j hij
  have hk : X + θ X ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed P, map_add,
      parabolic_complexTheta_involutive (P := P) X, add_comm]
  let Y : P.k := ⟨X + θ X,hk⟩
  have hY : Y ≠ 0 := by
    intro h
    have he : C.phi (X + θ X) i j = 0 := by
      change C.phi Y.val i j = 0
      rw [h]
      exact congrArg (fun M : Matrix J J ℂ ↦ M i j) (map_zero C.phi)
    rw [map_add, Matrix.add_apply,C.theta,hX] at he
    by_cases ho : i = opposite j
    · subst i
      rw [opposite_twice j, sign_swap, neg_mul, sign_sq] at he
      norm_num at he
    · simp [Matrix.single_apply,ho,Ne.symm ho] at he
  have heig : Y ∈ weightSpace P.k ((C.coord i - C.coord j) : D.h → ℂ) := by
    rw [mem_weightSpace]
    intro T
    obtain ⟨hx,hθ⟩ := C.unit_brackets hX T
    apply Subtype.ext
    change LieAlgebra.ad ℂ 𝔤 T.val.val (X + θ X) = (C.coord i - C.coord j) T • (X + θ X)
    rw [map_add,smul_add]
    exact congrArg₂ (· + ·) hx hθ
  let χ : LieModule.Weight ℂ D.h P.k := ⟨C.coord i - C.coord j, fun hz ↦ hY (by
    simpa only [hz,LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace P.k
      ((C.coord i - C.coord j) : D.h → ℂ) heig)⟩
  have hχ : χ.IsNonZero := by
    intro hz
    have h0 : (C.coord i - C.coord j) D.positiveElement = 0 := congrFun hz D.positiveElement
    simp [h0] at hp
  exact ⟨⟨χ,by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
    true_and] using hχ⟩,hp,rfl⟩

theorem long_root (i : Fin n) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧
      α.val.toLinear = weight C.q (axis i + axis i) := by
  rw [map_add,← sub_neg_eq_add]
  apply C.compact_unit_root (i := .inl i) (j := .inr i) (by simp)
  change 0 < ((weight C.q (axis i) - -weight C.q (axis i)) D.positiveElement).re
  rw [sub_neg_eq_add,LinearMap.add_apply,C.axis_eval,Complex.add_re]
  exact add_pos (C.positive i) (C.positive i)

theorem difference_root {i j : Fin n} (h : i < j) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧
      α.val.toLinear = weight C.q (axis i - axis j) := by
  rw [map_sub]
  apply C.compact_unit_root (i := .inl i) (j := .inl j) (by simp [h.ne])
  change 0 < ((weight C.q (axis i) - weight C.q (axis j)) D.positiveElement).re
  rw [LinearMap.sub_apply,C.axis_eval,C.axis_eval,Complex.sub_re,sub_pos]
  exact C.order h

end Matrices
end TypeC
end ClassicalFPP.SectionNine
