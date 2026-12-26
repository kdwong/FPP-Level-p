import ClassicalFPP.SectionFiveQuaternionicProductHighestFactors
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.SectionFiveDiagonalPrefix

/-! The original compact norm bound from the actual tensor prefix eigenvalues. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (a s : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (a s : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin s))) :=
  isKilling_complexification
private local instance (a s : ℕ) : AddCommGroup (originalQuaternionicSymplecticCartanPair a s).k := inferInstance
private local instance (a s : ℕ) : Module ℂ (originalQuaternionicSymplecticCartanPair a s).k := inferInstance

private theorem tensor_prefix_cost_positive (p q : ℕ) (hqp : q + 1 ≤ p + 1)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ)
    (ξ : Weight (p + 1)) (ζ lam : Weight (q + 1))
    (hδ : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight δ
      (originalQuaternionicRowWeight (p + 1) (q + 1) ξ ζ))
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * ((p + 1) - (q + 1)) + 1)
    (u : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (hu : u ≠ 0)
    (hdiag : ∀ j, j ≤ q + 1 →
      ((quaternionicCompactMatrixAction (p + 1) τ.action (minusculePrefixElement (p + 1) j).val).rTensor
        (Fin η.dim → ℂ) +
      (quaternionicCompactMatrixAction (q + 1) η.action (minusculePrefixElement (q + 1) j).val).lTensor
        (Fin τ.dim → ℂ)) u = (∑ i : Fin (q + 1), if i.val < j then (lam i : ℂ) else 0) • u) :
    (originalQuaternionicCompactWeightData (p + 1) (q + 1)).cost
        (originalQuaternionicRowWeight (p + 1) (q + 1) (0 : Weight (p + 1)) lam) ≤
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).cost
        (originalQuaternionicRowWeight (p + 1) (q + 1) ξ ζ) := by
  have hfac := originalQuaternionic_productType_highest_factors p q τ η δ hprod
    (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) (minusculeRowWeight (fun i ↦ (ζ i : ℂ))) hδ
  letI := τ.action
  let a₁ := (lieAction (Fin τ.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
  letI := η.action
  let a₂ := (lieAction (Fin η.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv (q + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ a₁
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin τ.dim → ℂ) := LieModule.compLieHom _ a₁
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) (Fin η.dim → ℂ) := LieRingModule.compLieHom _ a₂
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) (Fin η.dim → ℂ) := LieModule.compLieHom _ a₂
  letI := originalCompactType_symplecticIrreducible (p + 1) τ
  letI := originalCompactType_symplecticIrreducible (q + 1) η
  obtain ⟨v, hv⟩ := hfac.1
  obtain ⟨w, hw⟩ := hfac.2
  exact diagonal_weight_cost_minimum hqp ξ ζ lam hlam hbound v w hv hw u hu hdiag

/-- In all ranks, the original tensor prefix eigenvalues and the actual
original highest row imply the full residual compact norm comparison. -/
theorem originalQuaternionic_tensor_prefix_cost_minimum
    (a s : ℕ) (hsa : s ≤ a)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra a))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ)
    (ξ : Weight a) (ζ lam : Weight s)
    (hδ : (originalQuaternionicCompactWeightData a s).IsHighestWeight δ
      (originalQuaternionicRowWeight a s ξ ζ))
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * (a - s) + 1)
    (u : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (hu : u ≠ 0)
    (hdiag : ∀ j, j ≤ s →
      ((quaternionicCompactMatrixAction a τ.action (minusculePrefixElement a j).val).rTensor
        (Fin η.dim → ℂ) +
      (quaternionicCompactMatrixAction s η.action (minusculePrefixElement s j).val).lTensor
        (Fin τ.dim → ℂ)) u = (∑ i : Fin s, if i.val < j then (lam i : ℂ) else 0) • u) :
    (originalQuaternionicCompactWeightData a s).cost
        (originalQuaternionicRowWeight a s (0 : Weight a) lam) ≤
      (originalQuaternionicCompactWeightData a s).cost (originalQuaternionicRowWeight a s ξ ζ) := by
  cases s with
  | zero =>
    apply originalQuaternionic_residual_cost_minimum_of_le hsa ξ ζ lam hlam hbound
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp [prefixSum]
  | succ q =>
    cases a with
    | zero => omega
    | succ p => exact tensor_prefix_cost_positive p q hsa τ η δ hprod ξ ζ lam hδ hlam hbound u hu hdiag

end ClassicalFPP.SectionFive
