import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalPairedTurns
import AlgebraicFPP.SpinProductDerivative
import AlgebraicFPP.SpinLineSymmetry

/-! The paired half-turn is four times the product of the two infinitesimal generators. -/
set_option Elab.async false
noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}




variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W) (z w : ℂ)

theorem row_half_turn {i j : Fin n} (h : i ≠ j) (v : spinRow F z) :
    compactRow F z (coordinatePlane h (Multiplicative.ofAdd (-Real.pi))) v =
      (-2 : ℂ) • rowGenerator F z i j v := by
  apply Subtype.ext
  change fullRepresentation F (coordinatePlane h (Multiplicative.ofAdd (-Real.pi))) v.val =
    (-2 : ℂ) • SpinClifford.rotation F i j v.val
  rw [fullRepresentation_plane F (coordinatePlane_formula h)]
  simp only [neg_div,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two,
    Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_one,zero_smul,
    neg_smul,one_smul,sub_neg_eq_add,zero_add,SpinClifford.rotation]
  norm_num
  rw [smul_smul]
  norm_num

def leftPair (e : Fin c ↪ Fin n) {i j : Fin c} (h : i ≠ j) : SpinPlanes n c :=
  Sum.inl ⟨(e i,e j),fun he ↦ h (e.injective he)⟩

def rightPair (n : ℕ) {i j : Fin c} (h : i ≠ j) : SpinPlanes n c :=
  Sum.inr ⟨(i,j),h⟩

local notation "T" => pairGenerator (firstGenerator (rowGenerator F z)) (secondGenerator (rowGenerator G w))
local notation "R" => (firstRow c F z).tprod (secondRow n G w)

theorem paired_half_turn (e : Fin c ↪ Fin n) {i j : Fin c} (h : i ≠ j) :
    R (pairedTurn e i j h) = (4 : ℂ) • (T (leftPair e h) * T (rightPair n h)) := by
  refine TensorProduct.ext' fun v u ↦ ?_
  change compactRow F z (coordinatePlane (show e i ≠ e j from fun he ↦ h (e.injective he)) (Multiplicative.ofAdd (-Real.pi))) v ⊗ₜ[ℂ]
    compactRow G w (coordinatePlane h (Multiplicative.ofAdd (-Real.pi))) u =
    (4 : ℂ) • (T (leftPair e h) (T (rightPair n h) (v ⊗ₜ[ℂ] u)))
  rw [row_half_turn,row_half_turn,pairGenerator_tmul]
  simp only [leftPair,rightPair,firstGenerator,secondGenerator,LinearMap.zero_apply,
    TensorProduct.zero_tmul,zero_add,TensorProduct.tmul_zero,add_zero,pairGenerator_tmul,
    TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]
  norm_num

#print axioms paired_half_turn
end ClassicalFPP.SectionSeven.Axes
