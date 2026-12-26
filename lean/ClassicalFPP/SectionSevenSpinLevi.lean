import ClassicalFPP.SectionSevenSplitNorm
import ClassicalFPP.SectionSevenSplitAction

/-! The positive general linear subgroup of the spin Levi. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ) (hn : 0 < n)
local notation "Q" => splitForm n

/-- The homomorphism defined by (det A)^{-1/2} times the action
of A on the full exterior algebra. -/
def positiveLift (hn : 0 < n) : GLPos (Fin n) ℝ →* spinGroup (Q) where
  toFun A := by
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact ⟨realExterior n A, (mem_spinGroup_iff_even_norm_one_normalizes (Q)
      (splitForm_nondegenerate n) (realExteriorUnit n A)).mpr
        ⟨realExterior_even n A, realExterior_norm n A, realExterior_normalizes n A⟩⟩
  map_one' := Subtype.ext (map_one (realExterior n))
  map_mul' A B := Subtype.ext (map_mul (realExterior n) A B)

theorem positiveLift_projects (A : GLPos (Fin n) ℝ) (v w : Fin n → ℝ) :
    (spinVectorAction (Q) (positiveLift n hn A)).val (isotropicCoordinates v w) =
      isotropicCoordinates (A.val.val.mulVec v) (A.val.inv.transpose.mulVec w) := by
  apply clifford_ι_injective (Q)
  rw [ι_spinVectorAction, ← map_inv]
  change realExterior n A * CliffordAlgebra.ι (Q) (isotropicCoordinates v w) *
    realExterior n A⁻¹ = _
  rw [realExterior_intertwines, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- A splitting of the original real spin covering over the
general linear subgroup in its two mutually dual isotropic planes. -/
theorem general_linear_spin_lift (n : ℕ) (hn : 0 < n) :
    ∃ L : GLPos (Fin n) ℝ →* spinGroup (splitForm n),
      ∀ (A : GLPos (Fin n) ℝ) (v w : Fin n → ℝ),
        (spinVectorAction (splitForm n) (L A)).val (isotropicCoordinates v w) =
          isotropicCoordinates (A.val.val.mulVec v) (A.val.inv.transpose.mulVec w) :=
  ⟨positiveLift n hn, positiveLift_projects n hn⟩

theorem positiveLift_fibre (A : GLPos (Fin n) ℝ) (s : spinGroup (Q))
    (hs : ∀ v w, (spinVectorAction (Q) s).val (isotropicCoordinates v w) =
        isotropicCoordinates (A.val.val.mulVec v) (A.val.inv.transpose.mulVec w)) :
    s = positiveLift n hn A ∨ (s : CliffordAlgebra (Q)) = -(positiveLift n hn A : CliffordAlgebra (Q)) := by
  let t := positiveLift n hn A
  have h : spinVectorAction (Q) s = spinVectorAction (Q) t := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,w,rfl⟩ := isotropic_full x
    exact (hs v w).trans (positiveLift_projects n hn A v w).symm
  have he : spinVectorAction (Q) (s * t⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have hmul : (s : CliffordAlgebra (Q)) =
      ((s * t⁻¹ : spinGroup (Q)) : CliffordAlgebra (Q)) * (t : CliffordAlgebra (Q)) :=
    congrArg Subtype.val (inv_mul_cancel_right s t).symm
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases coe_eq_one_or_neg_one_of_spinVectorAction_eq_one (Q)
      (splitForm_nondegenerate n) _ he with h1 | h1
  · exact Or.inl (Subtype.ext (hmul.trans (by rw [h1, one_mul])))
  exact Or.inr (hmul.trans (by rw [h1, neg_one_mul]))

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {R : QuadraticForm ℝ W} (f : splitForm n →qᵢ R)

/-- The same lifting fixes the residual quadratic space pointwise. -/
theorem spinLevi_action (A : GLPos (Fin n) ℝ) (v w : Fin n → ℝ)
    (x : W) (hx : ∀ u, R.IsOrtho (f u) x) :
    (spinVectorAction R (spinMap f (positiveLift n hn A))).val
        (f (isotropicCoordinates v w) + x) =
      f (isotropicCoordinates (A.val.val.mulVec v) (A.val.inv.transpose.mulVec w)) + x := by
  rw [map_add, spinVectorAction_spinMap, positiveLift_projects,
    spinVectorAction_spinMap_eq_self_of_orthogonal f _ x hx]

end ClassicalFPP.SectionSeven
