import AlgebraicFPP.FrameIdeal
import AlgebraicFPP.OrthogonalFrameBlocks
import ClassicalFPP.SectionSixSignatureCoordinates
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.CartanEigenspaces

/-! The ideal of rotations of the larger zero part of the original
compact Levi and the corresponding ideal for zero grading. -/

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

local notation "D₀" => realOrthogonalSignatureMatrix E I F K
local notation "D₁" => orthogonalSignatureMatrix E I F K

/-- The defining matrix representation, in the original real axes. -/
def signatureMatrices : (𝔤) →ₗ⁅ℂ⁆ Matrix (N) (N) ℂ :=
  (skewAdjointMatricesLieSubalgebra (D₁)).incl.comp
    (signatureComplexificationEquiv E I F K).toLieHom

local notation "d" => signatureMatrices E I F K

theorem signatureMatrices_tmul (c : ℂ) (X : 𝔤₀) :
    (d) (c ⊗ₜ[ℝ] X) = c • X.val.map (algebraMap ℝ ℂ) :=
  signatureComplexificationEquiv_tmul_val E I F K c X

variable {A₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] 
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (hθ : P.theta = signatureRealCartan E I F K)
  {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  (A : Frame (OrthogonalCompactIndex E I F K) J M) (hD : A.form = (realOrthogonalSignatureMatrix E I F K) ∨ A.form = -(realOrthogonalSignatureMatrix E I F K))

include hθ hD in
theorem compact_form_commutes (X : P.k) :
    A.form.map (algebraMap ℝ ℂ) * (d) X.val = (d) X.val * A.form.map (algebraMap ℝ ℂ) := by
  have hx := (cartan_compact_iff_complexTheta_fixed P _).mp X.property
  rw [hθ] at hx
  have he := signatureComplexificationEquiv_cartan E I F K X.val
  rw [hx] at he
  have hm : (d) X.val = (D₁) * (d) X.val * (D₁) :=
    (congrArg Subtype.val he).trans (orthogonalSignatureCartan_val E I F K _)
  have hc : (D₁) * (d) X.val = (d) X.val * (D₁) := by
    have h := congrArg (fun Z ↦ Z * (D₁)) hm
    rw [Matrix.mul_assoc _ (D₁) (D₁),orthogonalSignatureMatrix_square,Matrix.mul_one] at h
    exact h.symm
  rcases hD with h|h
  · rw [h,realOrthogonalSignatureMatrix_map]
    exact hc
  have hn : (-(D₀)).map (algebraMap ℝ ℂ) = -(D₁) := by
    rw [← realOrthogonalSignatureMatrix_map]
    ext i j
    simp
  rw [h,hn,Matrix.neg_mul,Matrix.mul_neg,hc]

include hθ in
theorem angle_compact (Y : Matrix J J ℝ) (hy : Yᵀ = -Y)
    (X : 𝔤₀) (hX : X.val = A.rotation Y) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ P.k ∧ A.Supported ((d) ((1 : ℂ) ⊗ₜ[ℝ] X)) := by
  constructor
  · apply (cartan_compact_iff_complexTheta_fixed P _).mpr
    rw [hθ,complexificationLieEquiv_tmul]
    congr 1
    apply Subtype.ext
    rw [signatureRealCartan_eq_neg_transpose,hX,A.rotation_transpose,hy,A.rotation_neg,neg_neg]
  rw [signatureMatrices_tmul,one_smul,hX]
  exact A.rotation_supported Y

/-- The ideal of rotations of the indicated compact factor in the
ungraded case. -/
def ambientAngles (hθ : P.theta = signatureRealCartan E I F K)
    (hD : A.form = (D₀) ∨ A.form = -(D₀)) (hT : A.grading = 0) : LieIdeal ℂ P.k :=
  A.compactIdeal ((d).comp P.k.incl) (compact_form_commutes E I F K hθ A hD)
    (by intro X; simp [hT])

variable [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))] (Q : ProperThetaStableParabolic P B)
  (a : I → ℝ) (b : K → ℝ)
  (hg : Q.grading.val = Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
  (hT : A.grading = signatureRotationMatrix E I F K a b)

local notation "L" => Q.l.comap P.k.incl

include hg hT in
theorem compact_grading_commutes (X : L) :
    A.grading.map (algebraMap ℝ ℂ) * (d) X.val.val =
      (d) X.val.val * A.grading.map (algebraMap ℝ ℂ) := by
  have hx : ⁅Q.grading.val,X.val.val⁆ = 0 := Q.mem_levi_iff_grading_lie_eq_zero.mp X.property
  have he := congrArg (d) hx
  rw [LieHom.map_lie,map_zero,hg,signatureMatrices_tmul,Ring.lie_def,
    Matrix.smul_mul,Matrix.mul_smul,sub_eq_zero] at he
  rw [hT]
  exact smul_right_injective _ Complex.I_ne_zero he

/-- The distinguished ideal in the original compact Levi. -/
def leviAngles (hθ : P.theta = signatureRealCartan E I F K)
    (hD : A.form = (D₀) ∨ A.form = -(D₀))
    (hg : Q.grading.val = Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (hT : A.grading = signatureRotationMatrix E I F K a b) : LieIdeal ℂ (L) :=
  A.compactIdeal ((d).comp (P.k.incl.comp (L).incl))
    (fun X ↦ compact_form_commutes E I F K hθ A hD X.val)
    (compact_grading_commutes E I F K A Q a b hg hT)

end ClassicalFPP.OrthogonalReflection
