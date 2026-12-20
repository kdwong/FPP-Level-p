import ClassicalFPP.SectionFourZeroFactorCartan

/-! The unchanged original inclusion under interchange of the two Levi factors. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem matrixBlocks_swap {n p q : ℕ} (e : Fin n ≃ Fin p ⊕ Fin q)
    (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ) :
    (compactLeviProductMatrixReindex (e.trans (Equiv.sumComm _ _)) ℂ).symm
        (Matrix.fromBlocks B 0 0 A) =
      (compactLeviProductMatrixReindex e ℂ).symm (Matrix.fromBlocks A 0 0 B) := by
  let s := (Equiv.sumCongr e e).trans (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q))
  let e' := e.trans (Equiv.sumComm _ _)
  let t := (Equiv.sumCongr e' e').trans (Equiv.sumSumSumComm (Fin q) (Fin p) (Fin q) (Fin p))
  change (fun a b ↦ Matrix.fromBlocks B 0 0 A (t a) (t b)) =
    (fun a b ↦ Matrix.fromBlocks A 0 0 B (s a) (s b))
  ext (i | i) (k | k)
  all_goals
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    obtain ⟨k, rfl⟩ := e.symm.surjective k
    cases i <;> cases k <;>
      simp [s, t, e']

/-- Interchanging the two actual axis sets interchanges the two original
Levi factors without changing their ambient inclusion. -/
theorem contentLeviProductLieJoin_sumComm {n p q : ℕ} (c : Fin n → ℝ)
    (e : Fin n ≃ Fin p ⊕ Fin q)
    (x : originalGradedLevi p (c ∘ e.symm ∘ Sum.inl))
    (y : originalGradedLevi q (c ∘ e.symm ∘ Sum.inr)) :
    contentLeviProductLieJoin c (e.trans (Equiv.sumComm _ _)) (y, x) =
      contentLeviProductLieJoin c e (x, y) := by
  apply Subtype.ext
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  change contentLeviMatrix (contentLeviProductLieJoin c (e.trans (Equiv.sumComm _ _)) (y, x)) =
    contentLeviMatrix (contentLeviProductLieJoin c e (x, y))
  exact (contentLeviProductLieJoin_matrix c (e.trans (Equiv.sumComm _ _)) (y, x)).trans
    ((matrixBlocks_swap e _ _).trans (contentLeviProductLieJoin_matrix c e (x, y)).symm)

/-- The zero-first full symplectic inclusion is precisely the original
zero-second Levi inclusion on the same residual Lie algebra. -/
theorem zeroFactorProductLieEquiv_right {n : ℕ} (c : Fin n → ℝ)
    (x : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (contentLevelIndexSet c 0).card) ℝ) :
    zeroFactorProductLieEquiv c (x, 0) =
      contentLeviProductLieJoin c (zeroContentProductAxes c)
        (0, zeroGradeLieEquiv (c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr)
          (zeroContentProductAxes_zero_grading c) x) := by
  change contentLeviProductLieJoin c
    ((zeroContentProductAxes c).trans (Equiv.sumComm _ _))
      (zeroGradeLieEquiv (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl)
        (zeroFirstProductAxes_zero_grading c) x, 0) = _
  exact contentLeviProductLieJoin_sumComm c (zeroContentProductAxes c) 0 _

end ClassicalFPP.SectionFour
