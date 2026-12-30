import ClassicalFPP.SectionEightPlaneProducts
import ClassicalFPP.SectionEightPlaneCayley
import ClassicalFPP.DisjointMatrixCentralizer

/-! The split axes are central in the ordinary Levi. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice
local notation "E" i:arg => C.defining (C.splitPositive hd i)
local notation "F" i:arg => C.defining (C.splitNegative hd i)
local notation "A₀" i:arg => C.defining (C.splitAxis hd i)

theorem splitAxis_cube (i : Fin r) : A₀ i * A₀ i * A₀ i = A₀ i := by
  have h : A₀ i = E i + F i := by rw [splitAxis,map_add]
  have ht : E i * F i * F i = 0 := by
    rw [Matrix.mul_assoc,C.negative_product,Matrix.mul_zero]
  have hu : F i * E i * E i = 0 := by
    rw [Matrix.mul_assoc,C.positive_product,Matrix.mul_zero]
  rw [h]
  simp only [Matrix.add_mul,Matrix.mul_add,C.positive_product,C.negative_product,zero_add,
    add_zero,ht,hu,C.positive_negative_triple,C.negative_positive_triple,
    Matrix.mul_zero,Matrix.zero_mul]

theorem splitAxis_disjoint (i j : Fin r) (h : j ≠ i) : A₀ i * A₀ j = 0 := by
  have he : A₀ i = E i + F i := by rw [splitAxis,map_add]
  rw [he,Matrix.add_mul,C.positive_axis_other hd i j h,C.negative_axis_other hd i j h,add_zero]

theorem defining_injective : Function.Injective C.defining := by
  intro X Y he
  exact C.phi.injective (Subtype.ext he)

/-- Unlike a compact stabilizer, the full Lie centralizer need not
preserve the two root spaces separately. It centralizes their sum. -/
theorem splitAxis_central {X : 𝔤} (h : ⁅C.splitElement hd,X⁆ = 0) (i : Fin r) :
    ⁅C.splitAxis hd i,X⁆ = 0 := by
  let d (j : Fin r) := (r:ℂ) - j.val
  have hn (j : Fin r) : d j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
  have hi : Function.Injective fun j ↦ d j ^ 2 := by
    intro j k he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · apply Fin.ext
      exact_mod_cast (show (j.val:ℂ) = k.val from sub_right_inj.mp he)
    have hx := congrArg Complex.re he
    simp only [d,Complex.sub_re,Complex.natCast_re,Complex.neg_re] at hx
    have hj : (j.val:ℝ) < r := by exact_mod_cast j.isLt
    have hk : (k.val:ℝ) < r := by exact_mod_cast k.isLt
    linarith
  have hm := congrArg C.defining h
  rw [LieHom.map_lie,map_zero,Ring.lie_def,sub_eq_zero,splitElement,map_sum] at hm
  simp only [map_smul] at hm
  have ht := commutes_disjoint_matrices (fun j ↦ A₀ j) d hn hi (C.splitAxis_cube hd)
    (C.splitAxis_disjoint hd) (C.defining X) hm.symm i
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,Ring.lie_def,sub_eq_zero]
  exact ht.symm

end ClassicalFPP.SectionEight.StarCoordinates
