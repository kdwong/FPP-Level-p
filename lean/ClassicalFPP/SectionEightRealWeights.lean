import AlgebraicFPP.CartanAdjointRoots
import ClassicalFPP.SectionEightFullRoots
import ClassicalFPP.SectionEightWeights

/-! Reality and dominance on both weight lattices in Section 8. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

/-- The restriction of a full root is real on the imaginary compact Cartan.
Indeed the corresponding adjoint operator is self-adjoint. -/
theorem restricted_real (α : Q.C.h.root) : T.IsRealWeight (T.root α) := by
  intro H Y hY
  have ha : P.compactAdjoint (T.includeCompact H).val = (T.includeCompact H).val := by
    rw [T.include_eq,CartanPair.compactAdjoint,hY,complexificationConjugation_tmul,
      Complex.conj_I,TensorProduct.neg_tmul,← hY,map_neg,
      P.complexificationTheta_fixed H.val.property,neg_neg]
  obtain ⟨v,hv,hv0⟩ := α.1.exists_ne_zero
  have he := P.compactAdjoint_ad (T.includeCompact H).val v v
  rw [ha] at he
  change P.cartanHermitianForm ⁅T.includeCompact H,v⁆ v =
    P.cartanHermitianForm v ⁅T.includeCompact H,v⁆ at he
  rw [IsKilling.lie_eq_smul_of_mem_rootSpace hv,map_smulₛₗ,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at he
  have hn : P.cartanHermitianForm v v ≠ 0 := by
    intro h
    have hp := P.cartanHermitianForm_positive v hv0
    rw [h,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hn he)

theorem coordinate_real [Nontrivial (Fin n)] (i : Fin n) : T.IsRealWeight (C.basis i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  let e := C.fullBasis T
  have hm : e i - e j ∈ Set.range Q.C.rootSystem.root := by
    rw [C.full_root_range T]
    exact ⟨sub_ne_zero.mpr (e.injective.ne hj.symm),.inr ⟨i,j,hj.symm,.inl rfl⟩⟩
  have hp : e i + e j ∈ Set.range Q.C.rootSystem.root := by
    rw [C.full_root_range T]
    exact ⟨basis_pair_sum_ne_zero e i j hj.symm,.inr ⟨i,j,hj.symm,.inr (.inl rfl)⟩⟩
  obtain ⟨α,hα⟩ := hm
  obtain ⟨β,hβ⟩ := hp
  intro H Y hY
  have h₁ := restricted_real T α H Y hY
  have h₂ := restricted_real T β H Y hY
  simp only [BottomLayerCartan.root,LinearMap.comp_apply,hα,hβ,e,
    LinearMap.sub_apply,LinearMap.add_apply,C.fullBasis_include,Complex.add_im,Complex.sub_im]
    at h₁ h₂
  rw [C.basis_apply]
  linarith only [h₁,h₂]

theorem weight_real [Nontrivial (Fin n)] (m : Fin n → ℤ) : T.IsRealWeight (C.weight m) := by
  intro H Y hY
  rw [← C.basis.sum_repr (C.weight m),LinearMap.sum_apply,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [weight,realCoordinateWeightMap_coefficients,LinearMap.smul_apply,smul_eq_mul,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,C.coordinate_real T i H Y hY,mul_zero]

theorem compact_dominant [Nontrivial (Fin n)] {m : Fin n → ℤ} (hm : Antitone m) :
    T.compactDominant (C.weight m) :=
  ⟨C.weight_real T m,C.weight_dominant hm⟩

end StarCoordinates
end ClassicalFPP.SectionEight
