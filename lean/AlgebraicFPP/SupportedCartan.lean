import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureIdeal
import AlgebraicFPP.RotationRows
import ClassicalFPP.SectionSixRealCompactCartan

/-! A compact weight on the zero summand of the larger factor. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K
local notation "u" => firstAxis E I F K
local notation "v" => secondAxis E I F K
local notation "D₀" => realOrthogonalSignatureMatrix E I F K
local notation "T₀" => signatureRotationMatrix E I F K

variable [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (hθ : P.theta = signatureRealCartan E I F K)
  (D : CompactWeightData P) (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "q" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "b₀" => Basis.ofEquivFun (q)
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "d" => signatureMatrices E I F K

theorem compact_entry (T : D.h) (p : I ⊕ K) :
    (d) T.val.val ((v) p) ((u) p) = Complex.I * ((q) T p) := by
  have he := signature_compact_complex_coordinates_ambient E I F K P hθ D hD ((q) T)
  rw [LinearEquiv.symm_apply_apply] at he
  change T.val.val = _ at he
  rw [he,map_sub,signatureMatrices_tmul,signatureMatrices_tmul,one_smul,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.map_apply]
  simp only [signatureRotation,rotation_entry,smul_eq_mul]
  have h (x : ℂ) : Complex.I * (x.re : ℂ) - (x.im : ℂ) = Complex.I * x := by
    conv_rhs => rw [← Complex.re_add_im x]
    rw [mul_add,← mul_assoc,mul_comm Complex.I (x.im : ℂ),mul_assoc,
      Complex.I_mul_I,mul_neg_one,sub_eq_add_neg]
  cases p with
  | inl i => exact h ((q) T (.inl i))
  | inr j => exact h ((q) T (.inr j))

variable {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  (A : Frame (OrthogonalCompactIndex E I F K) J M) (s : ℝ) (a : I → ℝ) (b : K → ℝ)
  (hform : A.form = s • (realOrthogonalSignatureMatrix E I F K)) (hT : A.grading = (signatureRotationMatrix E I F K) a b)

include hform hT in
/-- Vanishing on all the indicated plane generators implies
vanishing on the entire Cartan part of the ideal. -/
theorem weight_zero (ζ : Dual ℂ D.h)
    (hz : ∀ p, s * planeSign p = 1 → Sum.elim a b p = 0 → ζ ((b₀) p) = 0)
    (T : D.h) (ht : A.Supported ((d) T.val.val)) : ζ T = 0 := by
  conv_lhs => rw [← (b₀).sum_repr T,map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_smul, Basis.ofEquivFun_repr_apply]
  by_cases hp : (q) T p = 0
  · rw [hp,zero_smul]
  have he : (d) T.val.val ((v) p) ((u) p) ≠ 0 := by
    rw [compact_entry E I F K P hθ D hD]
    exact mul_ne_zero Complex.I_ne_zero hp
  obtain ⟨hs,ha⟩ := supported_entry E I F K a b A s hform hT _ ht p he
  rw [hz p hs ha,smul_zero]

variable [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hg : Q.grading.val = Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)

include hg in
theorem shift_zero_plane (p : I ⊕ K) (hp : Sum.elim a b p = 0) :
    C.noncompactShift ((b₀) p) = 0 := by
  let t := (Pi.single p 1 : I ⊕ K → ℝ)
  have hz (j : I ⊕ K) (hj : Sum.elim a b j ≠ 0) : t j = 0 :=
    Pi.single_eq_of_ne (show j ≠ p by rintro rfl; exact hj hp) _
  have he := signature_compact_real_coordinates_ambient E I F K P hθ D hD t
  have ht : (fun j ↦ (t j : ℂ)) = (Pi.single p 1 : I ⊕ K → ℂ) := by
    funext j
    by_cases h : j = p <;> simp [t,Pi.single_apply,h]
  rw [ht] at he
  simp only [Basis.coe_ofEquivFun]
  exact signature_bottomLayer_shift_zero E I F K Q C hθ a (fun i ↦ t (.inl i))
    b (fun k ↦ t (.inr k)) hg _ he (fun i ↦ hz (.inl i)) (fun k ↦ hz (.inr k))

end ClassicalFPP.OrthogonalReflection
