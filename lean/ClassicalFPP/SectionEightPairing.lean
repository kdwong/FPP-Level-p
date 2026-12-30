import ClassicalFPP.SectionEightRestriction
import ClassicalFPP.PairedRowCoroots

/-! Signs of the two kinds of root pairings without choosing a common scale. -/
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

theorem real_weight [Nontrivial (Fin n)] (x : Fin n → ℝ) :
    T.IsRealWeight (realCoordinateWeightMap C.basis x) := by
  intro H Y hY
  rw [← C.basis.sum_repr (realCoordinateWeightMap C.basis x),LinearMap.sum_apply,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [realCoordinateWeightMap_coefficients,LinearMap.smul_apply,smul_eq_mul,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,C.coordinate_real T i H Y hY,mul_zero]

theorem lift_weight (x : Fin n → ℝ) :
    (realCoordinateWeightMap C.basis x).comp T.projectCompact =
      realCoordinateWeightMap (C.fullBasis T) x := by
  have h (Z : Q.C.h) (i : Fin n) : C.basis i (T.projectCompact Z) = C.fullBasis T i Z := by
    rw [C.basis_apply,C.fullBasis_apply]
    rfl
  ext Z
  rw [LinearMap.comp_apply,← C.basis.sum_repr (realCoordinateWeightMap C.basis x),
    ← (C.fullBasis T).sum_repr (realCoordinateWeightMap (C.fullBasis T) x)]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,realCoordinateWeightMap_coefficients,h]

variable [Nontrivial (Fin n)]

/-- In equal rank the scale is half the squared norm of the restricted
root. No comparison of the scales of distinct simple factors is required. -/
theorem pairing_formula (α : Q.C.h.root) (x : Fin n → ℝ) (c : ℝ)
    (hc : Q.C.rootSystem.coroot' α (realCoordinateWeightMap (C.fullBasis T) x) = (c : ℂ)) :
    D.weightForm (realCoordinateWeightMap C.basis x) (T.root α) =
      D.weightForm (T.root α) (T.root α) / 2 * c := by
  have hr := restricted_real T α
  have he := complex_invariantForm_two_mul_apply_root Q.C.rootSystem T.form α
    (realCoordinateWeightMap (C.fullBasis T) x)
  rw [hc] at he
  have he' := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] at he'
  rw [T.form_agrees _ _ (C.real_weight T x) hr,T.form_agrees _ _ hr hr,
    C.root_lift T,C.lift_weight T]
  linear_combination he' / 2

include T in
theorem difference_formula {i j : Fin n} (hij : i ≠ j) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Fin n → ℝ,
      D.weightForm (realCoordinateWeightMap C.basis x) (C.basis i - C.basis j) =
        a * (x i - x j) := by
  have hv : C.fullBasis T i - C.fullBasis T j ∈ Set.range Q.C.rootSystem.root := by
    rw [C.full_root_range T]
    exact ⟨sub_ne_zero.mpr ((C.fullBasis T).injective.ne hij),.inr ⟨i,j,hij,.inl rfl⟩⟩
  obtain ⟨α,hα⟩ := hv
  have he : T.root α = C.basis i - C.basis j := by
    ext H
    simp only [BottomLayerCartan.root,LinearMap.comp_apply,hα,LinearMap.sub_apply,
      C.fullBasis_include,C.basis_apply]
  refine ⟨_,div_pos (D.positive (T.root α) (C.root_nonzero T α)) (by norm_num : (0 : ℝ) < 2),fun x ↦ ?_⟩
  rw [← he]
  apply C.pairing_formula T α x
  rw [complex_orthogonal_difference_corootFunctional Q.C.rootSystem
    (Fin 0) (C.fullBasis T) (C.full_root_range T) α i j hij hα]
  simp only [LinearMap.sub_apply,Module.Basis.coord_apply,realCoordinateWeightMap_coefficients,
    Complex.ofReal_sub]

include T in
theorem sum_formula {i j : Fin n} (hij : i ≠ j) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Fin n → ℝ,
      D.weightForm (realCoordinateWeightMap C.basis x) (C.basis i + C.basis j) =
        a * (x i + x j) := by
  have hv : C.fullBasis T i + C.fullBasis T j ∈ Set.range Q.C.rootSystem.root := by
    rw [C.full_root_range T]
    exact ⟨basis_pair_sum_ne_zero (C.fullBasis T) i j hij,.inr ⟨i,j,hij,.inr (.inl rfl)⟩⟩
  obtain ⟨α,hα⟩ := hv
  have he : T.root α = C.basis i + C.basis j := by
    ext H
    simp only [BottomLayerCartan.root,LinearMap.comp_apply,hα,LinearMap.add_apply,
      C.fullBasis_include,C.basis_apply]
  refine ⟨_,div_pos (D.positive (T.root α) (C.root_nonzero T α)) (by norm_num : (0 : ℝ) < 2),fun x ↦ ?_⟩
  rw [← he]
  apply C.pairing_formula T α x
  rw [complex_orthogonal_sum_corootFunctional Q.C.rootSystem
    (Fin 0) (C.fullBasis T) (C.full_root_range T) α i j hij hα]
  simp only [LinearMap.add_apply,Module.Basis.coord_apply,realCoordinateWeightMap_coefficients,
    Complex.ofReal_add]

end StarCoordinates
end ClassicalFPP.SectionEight
