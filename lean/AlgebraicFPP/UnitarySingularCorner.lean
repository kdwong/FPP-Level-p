import AlgebraicFPP.UnitaryAdjacentProjection
import AlgebraicFPP.UnitaryFrontParameter
import AlgebraicFPP.UnitaryCompactUpper

/-! The adjacent parabolic of a balanced unitary block. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k
local notation "M" => UnitaryMatrixLie p q

/-- For the shortest pair of opposite coordinates there is no
intervening slot in a balanced block. -/
def adjacent (hb : (d.block k).topSize = (d.block k).bottomSize) (i : Fin (r))
    (hi : i.val + 1 = (r)) : UnitarySingular.Adjacent (I) (Fin d.length) where
  block x := (o x).1
  index x := (o x).2.val
  unique := d.order_eq_of_block_position o
  first := (a₀).first i
  last := (a₀).last i
  same := by rw [order_first,order_last]
  next := by
    rw [order_first,order_last]
    change i.val + 1 = (front d k i).rev.val
    rw [Fin.val_rev]
    simp only [front]
    omega

variable (hb : (d.block k).topSize = (d.block k).bottomSize)
  (i : Fin (min (d.block k).topSize (d.block k).bottomSize))
  (hi : i.val + 1 = min (d.block k).topSize (d.block k).bottomSize)

local notation "U" => adjacent d o k hb i hi

/-- The diagonal projection of either definite factor belongs to
the adjacent parabolic and generates its one additional direction. -/
def corner (s : ℂ) (hs : s*s = 1) : (U).Corner where
  H := (a₀).unit s s i i
  square := by rw [PairedAxes.unit_mul,hs]; norm_num
  below := by
    change (a₀).unit s s i i ((a₀).last i) ((a₀).first i) ≠ 0
    have hn : s ≠ 0 := by intro h; rw [h,zero_mul] at hs; exact zero_ne_one hs
    have he := (a₀).separate i i
    simp [PairedAxes.unit,vecMulVec_apply,PairedAxes.vector,Pi.single_apply,he,he.symm,hn]
  rows := by
    intro x y h e
    change x ≠ (a₀).first i at h
    change x ≠ (a₀).last i at e
    simp only [PairedAxes.unit,Matrix.smul_apply,vecMulVec_apply,PairedAxes.vector,
      Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne e,
      smul_zero,add_zero,zero_mul]
  cols := by
    intro x y h e
    change y ≠ (a₀).first i at h
    change y ≠ (a₀).last i at e
    simp only [PairedAxes.unit,Matrix.smul_apply,vecMulVec_apply,PairedAxes.vector,
      Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne e,
      smul_zero,add_zero,mul_zero]

/-- The entries of the differential on the split diagonal. -/
def diagonalParameter (x : I) : ℂ :=
  ((d.leviContent (o x).1 + d.splitExponent (o x) + d.splitRho (o x) : ℝ) : ℂ)

theorem adjacent_weight (hz : (d.block k).exponent i = 0) :
    diagonalParameter d o (U).first = (d.leviContent k : ℂ) + 1/2 := by
  change diagonalParameter d o ((a₀).first i) = _
  unfold diagonalParameter
  rw [Complex.ofReal_add,Complex.ofReal_add,front_exponent,front_rho d o k hb,hz,hi,
    order_first]
  simp

end UnitaryDeterminant

end ClassicalFPP
