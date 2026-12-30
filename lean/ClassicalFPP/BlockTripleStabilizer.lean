import ClassicalFPP.RegularTripleStabilizer
import ClassicalFPP.FixedEigenvalueSums

/-! Sums of root vectors fixed on the walls of a split chamber. -/
noncomputable section
open LieAlgebra
open scoped Classical
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g]
  (T E F : ι → g) (ht : ∀ i, IsSl2Triple (T i) (E i) (F i))
  (hc : ∀ i j, i ≠ j → ⁅E i,E j + F j⁆ = 0 ∧ ⁅F i,E j + F j⁆ = 0)
  (hh : ∀ i j, i ≠ j → ⁅E i,T j⁆ = 0 ∧ ⁅F i,T j⁆ = 0)
  (d : ι → ℂ)

local notation "A" => ∑ i, d i • (E i + F i)

include ht hc hh in
/-- Let $d_i$ be the split heights. A linear combination of the positive
or negative root vectors is fixed if its coefficients are constant on
equal heights and vanish on the zero heights. -/
theorem fixes_block_triples (hd : ∀ i j, d i ^ 2 = d j ^ 2 → d i = d j)
    (Z : g) (hz : ∀ i, ⁅Z,E i⁆ = (2:ℂ) • E i ∧ ⁅Z,F i⁆ = -((2:ℂ) • F i))
    (σ : g ≃ₗ⁅ℂ⁆ g) (hZ : σ Z = Z) (hA : σ (A) = (A))
    (y : ι → ℂ) (hy : ∀ i j, d i = d j → y i = y j) (hzero : ∀ i, d i = 0 → y i = 0) :
    σ (∑ i, y i • E i) = ∑ i, y i • E i ∧
    σ (∑ i, y i • F i) = ∑ i, y i • F i := by
  have he : ⁅Z,(A)⁆ = ∑ j, (2 * d j) • (E j - F j) := by
    rw [lie_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [lie_smul,lie_add,(hz j).1,(hz j).2]
    module
  let D := ad ℂ g (A)
  have hσ (v : g) : (D * D) (σ v) = σ ((D * D) v) := by
    change ⁅(A),⁅(A),σ v⁆⁆ = σ ⁅(A),⁅(A),v⁆⁆
    rw [LieEquiv.map_lie,LieEquiv.map_lie,hA]
  have hd' (i j) (h : 4 * d i ^ 2 = 4 * d j ^ 2) : d i = d j :=
    hd i j (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) h)
  have hw : σ (∑ i, y i • (E i - F i)) = ∑ i, y i • (E i - F i) := by
    refine fixed_eigenvalue_sums (D * D) σ.toLinearEquiv.toLinearMap hσ
      (fun j ↦ E j - F j) _ (fun j ↦ 2 * d j) y
      (adjoint_square_on_triple T E F ht hc hh d) ?_
      (fun i j h ↦ congrArg (2 * ·) (hd' i j h)) (fun i j h ↦ hy _ _ (hd' i j h))
      (fun i h ↦ hzero i ((mul_eq_zero.mp h).resolve_left (by norm_num)))
    change σ (∑ j, (2 * d j) • (E j - F j)) = _
    rw [← he,LieEquiv.map_lie,hZ,hA]
  let U := ∑ i, y i • E i
  let V := ∑ i, y i • F i
  simp only [smul_sub,Finset.sum_sub_distrib] at hw
  have h₁ : σ (U-V) = U-V := hw
  have h₂ : ⁅Z,U-V⁆ = (2:ℂ) • (U+V) := by
    unfold U V
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,lie_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sub,lie_smul,lie_smul,(hz i).1,(hz i).2]
    module
  have h₃ : σ (U+V) = U+V := by
    apply smul_right_injective g (by norm_num : (2:ℂ) ≠ 0)
    change (2:ℂ) • σ (U+V) = (2:ℂ) • (U+V)
    rw [← map_smul,← h₂,LieEquiv.map_lie,hZ,h₁]
  have h₄ : σ U = U := by
    apply smul_right_injective g (by norm_num : (2:ℂ) ≠ 0)
    change (2:ℂ) • σ U = (2:ℂ) • U
    rw [← map_smul,show (2:ℂ) • U = (U+V)+(U-V) by module,map_add,h₃,h₁]
  rw [map_add,h₄] at h₃
  exact ⟨h₄,add_left_cancel h₃⟩

end ClassicalFPP
