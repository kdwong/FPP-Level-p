import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndMatrices
import AlgebraicFPP.PlaneOddClifford

/-! The bracket normalization of the odd orthogonal summand. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace ClassicalFPP.SectionSeven
open Axes SpinClifford
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I J g V : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

private theorem turn_bracket {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅skewUnit j i,skewUnit k i⁆ = skewUnit k j := by
  simp only [Ring.lie_def,skewUnit,sub_mul,mul_sub,matrix_unit_prod,
    if_neg hij,if_neg hij.symm,if_neg hik,if_neg hik.symm,if_neg hjk,if_neg hjk.symm]
  abel <;> ac_rfl

theorem double_rotations (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (hl : Function.Injective L)
    (e : I ↪ J) (K : I → I → g)
    (hk : ∀ i j, i ≠ j → L (K i j) = skewUnit (e j) (e i))
    (d : g →ₗ⁅ℂ⁆ End ℂ V) :
    DoubleRotations (fun i j ↦ (2 : ℂ) • d (K i j)) := by
  constructor
  · intro i j hij
    have he : K j i = -K i j := hl (by rw [hk _ _ hij.symm,map_neg,hk _ _ hij,PlaneEnd.skew_neg])
    rw [he,map_neg,smul_neg]
  intro i j k hij hik hjk
  have he : ⁅K i j,K i k⁆ = K j k := by
    apply hl
    rw [L.map_lie,hk _ _ hij,hk _ _ hik,hk _ _ hjk]
    exact turn_bracket (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
  rw [smul_lie,lie_smul,←d.map_lie,he]

theorem exists_odd_spin_action [Fintype I] (hc : Odd (Fintype.card I))
    (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (hl : Function.Injective L)
    (e : I ↪ J) (K : I → I → g)
    (hk : ∀ i j, i ≠ j → L (K i j) = skewUnit (e j) (e i))
    (d : g →ₗ⁅ℂ⁆ End ℂ V) {a b : I} (hab : a ≠ b)
    (hs : ((2 : ℂ) • d (K a b)) * ((2 : ℂ) • d (K a b)) = -1) :
    ∃ F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ V,
      ∀ i j, i ≠ j → d (K i j) = planeJ F i j := by
  obtain ⟨F,hF⟩ := (double_rotations L hl e K hk d).plane_action hab hs hc
  exact ⟨F,fun i j hij ↦ smul_right_injective (End ℂ V) (by norm_num : (2:ℂ) ≠ 0) (hF i j hij)⟩

end ClassicalFPP.SectionSeven
