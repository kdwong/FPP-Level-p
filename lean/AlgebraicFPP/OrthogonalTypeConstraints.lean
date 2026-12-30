import AlgebraicFPP.OrthogonalUnitaryWeights
import ClassicalFPP.UnitaryRowCost
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.OppositeInducedPrimitive
import ClassicalFPP.LowestTypeShiftedNorm

/-! The grading controls the central weight of the unitary factor.
The bottom-layer shift preserves differences of squared norms. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {η ν : Dual ℂ D.h}

variable {a b p q : ℕ} {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}
  (h₁ : ∀ i, (e (.inl (l i)) C.compactGrading).re = 1)
  (h₂ : ∀ j, (e (.inr (r j)) C.compactGrading).re = 1)
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "ω" => orthogonalUnitaryWeight e l r

include h₁ h₂ in
theorem plane_weight_grading (w : UnitaryWeight p q) :
    ((ω w) C.compactGrading).re = w.rowTotal := by
  simp only [orthogonalUnitaryWeight,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h₁,h₂,mul_one,
    UnitaryWeight.rowTotal]

include h₁ h₂ in
theorem BottomLayerCartan.plane_constraints {Z : Representations.{0} Q.leviPair}
    (hi : Z.IsIrreducible) (lam : Dual ℂ Q.C.h) (hc : Q.HasLeviInfinitesimalCharacter Z lam)
    {τ σ : LeviCompactType B} {ξ μ : Dual ℂ D.h}
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift)
    (v w : UnitaryWeight p q) (ho : σ.Occurs Z.coaction)
    (hσ : C.IsLeviHighestWeight σ (ξ + (ω w - ω v))) :
    w.rowTotal = v.rowTotal ∧ D.cost μ ≤ D.cost (μ + (ω w - ω v)) := by
  constructor
  · obtain ⟨p,_,hψ⟩ := hc
    obtain ⟨s,hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hψ
    have he := (C.grading_scalar_eq_of_leviHighestWeight Z τ ξ hτ.2.1 hτ.1 s hs).symm.trans
      (C.grading_scalar_eq_of_leviHighestWeight Z σ _ hσ ho s hs)
    rw [LinearMap.add_apply,LinearMap.sub_apply] at he
    have hw := congrArg Complex.re (sub_eq_zero.mp (add_left_cancel ((add_zero _).trans he)).symm)
    rwa [plane_weight_grading C h₁ h₂,plane_weight_grading C h₁ h₂] at hw
  have h := C.shifted_cost_sub_eq_levi_cost_sub Z hi lam hc τ σ ξ _ hτ.2.1 hσ hτ.1 ho
  rw [hμ,add_right_comm ξ C.noncompactShift]
  rw [← sub_nonneg,h]
  exact sub_nonneg.mpr (hτ.2.2 σ _ ho hσ)

end ClassicalFPP
