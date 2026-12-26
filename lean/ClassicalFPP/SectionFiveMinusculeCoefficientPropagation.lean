import ClassicalFPP.SectionFiveMinusculePositive
import ClassicalFPP.SectionFiveTensorHighest

/-! Positive-root propagation of the nonzero defining coefficients. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "E" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance propagatedDefiningLieRingModule : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance propagatedDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

private theorem differenceRoot_positive_basis (a b : Fin (n + 1)) :
    ⁅minusculeDifferenceRoot a b, (Pi.single (.inl b) 1 : E)⁆ = Pi.single (.inl a) 1 := by
  change (minusculeDifferenceRoot a b).val.toLin' (Pi.single (.inl b) 1) = _
  ext (j | j) <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec_single_one, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single, Pi.single_apply, eq_comm]

private theorem differenceRoot_negative_basis (a b : Fin (n + 1)) :
    ⁅minusculeDifferenceRoot a b, (Pi.single (.inr a) 1 : E)⁆ = -Pi.single (.inr b) 1 := by
  change (minusculeDifferenceRoot a b).val.toLin' (Pi.single (.inr a) 1) = _
  ext (j | j) <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec_single_one, minusculeDifferenceRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      Matrix.single, Pi.single_apply, eq_comm]

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) M]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) M]

private theorem adjacent_positive_coefficient
    (χ : Module.Dual ℂ h) (v : M) (hv : IsHighestWeightVector h P χ v)
    (q : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hq : ∀ X : g, ∀ z, q ⁅X, z⁆ = ⁅X, q z⁆) (i : Fin n)
    (hi : q (v ⊗ₜ[ℂ] Pi.single (.inl i.castSucc) 1) ≠ 0) :
    q (v ⊗ₜ[ℂ] Pi.single (.inl i.succ) 1) ≠ 0 := by
  intro hz
  have hroot : minusculeDifferenceRoot i.castSucc i.succ ∈ P :=
    LieSubalgebra.subset_lieSpan ⟨Sum.inl i, rfl⟩
  have he := hq (minusculeDifferenceRoot i.castSucc i.succ)
    (v ⊗ₜ[ℂ] Pi.single (.inl i.succ) 1)
  rw [TensorProduct.LieModule.lie_tmul_right, hv.2.2 _ hroot,
    differenceRoot_positive_basis, TensorProduct.zero_tmul, zero_add, hz, lie_zero] at he
  exact hi he

private theorem adjacent_negative_coefficient
    (χ : Module.Dual ℂ h) (v : M) (hv : IsHighestWeightVector h P χ v)
    (q : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hq : ∀ X : g, ∀ z, q ⁅X, z⁆ = ⁅X, q z⁆) (i : Fin n)
    (hi : q (v ⊗ₜ[ℂ] Pi.single (.inr i.succ) 1) ≠ 0) :
    q (v ⊗ₜ[ℂ] Pi.single (.inr i.castSucc) 1) ≠ 0 := by
  intro hz
  have hroot : minusculeDifferenceRoot i.castSucc i.succ ∈ P :=
    LieSubalgebra.subset_lieSpan ⟨Sum.inl i, rfl⟩
  have he := hq (minusculeDifferenceRoot i.castSucc i.succ)
    (v ⊗ₜ[ℂ] Pi.single (.inr i.castSucc) 1)
  rw [TensorProduct.LieModule.lie_tmul_right, hv.2.2 _ hroot,
    differenceRoot_negative_basis, TensorProduct.zero_tmul, zero_add,
    TensorProduct.tmul_neg, map_neg, hz, lie_zero] at he
  exact hi (neg_eq_zero.mp he)

/-- A nonzero positive defining coefficient propagates to every later
coordinate, using only the original positive simple roots. -/
theorem minuscule_positive_coefficient_nonzero_of_le
    (χ : Module.Dual ℂ h) (v : M) (hv : IsHighestWeightVector h P χ v)
    (q : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hq : ∀ X : g, ∀ z, q ⁅X, z⁆ = ⁅X, q z⁆)
    (i : Fin (n + 1)) (hi : q (v ⊗ₜ[ℂ] Pi.single (.inl i) 1) ≠ 0) :
    ∀ j : Fin (n + 1), i ≤ j → q (v ⊗ₜ[ℂ] Pi.single (.inl j) 1) ≠ 0 := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro hij
    have he : i = 0 := le_antisymm hij (Fin.zero_le _)
    simpa only [he] using hi
  | succ j ih =>
    intro hij
    by_cases hle : i ≤ j.castSucc
    · exact adjacent_positive_coefficient χ v hv q hq j (ih hle)
    · have hi₁ : i.val ≤ j.val + 1 := hij
      have hi₂ : ¬ i.val ≤ j.val := hle
      have he : i = j.succ := Fin.ext (by change i.val = j.val + 1; omega)
      simpa only [he] using hi

/-- A nonzero negative defining coefficient propagates to every earlier
coordinate, by the same positive simple-root action. -/
theorem minuscule_negative_coefficient_nonzero_of_le
    (χ : Module.Dual ℂ h) (v : M) (hv : IsHighestWeightVector h P χ v)
    (q : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hq : ∀ X : g, ∀ z, q ⁅X, z⁆ = ⁅X, q z⁆)
    (j : Fin (n + 1)) (hj : q (v ⊗ₜ[ℂ] Pi.single (.inr j) 1) ≠ 0) :
    ∀ i : Fin (n + 1), i ≤ j → q (v ⊗ₜ[ℂ] Pi.single (.inr i) 1) ≠ 0 := by
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    intro hij
    have he : j = Fin.last n := le_antisymm (Fin.le_last _) hij
    simpa only [he] using hj
  | cast i ih =>
    intro hij
    by_cases hle : i.succ ≤ j
    · exact adjacent_negative_coefficient χ v hv q hq i (ih hle)
    · have hi₁ : i.val ≤ j.val := hij
      have hi₂ : ¬ i.val + 1 ≤ j.val := hle
      have he : j = i.castSucc := Fin.ext (by change j.val = i.val; omega)
      simpa only [he] using hj

end ClassicalFPP.SectionFive
