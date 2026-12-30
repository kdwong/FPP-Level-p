import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrame
import AlgebraicFPP.SignatureBlockCentralizer
import AlgebraicFPP.OrthogonalRealEntries
import AlgebraicFPP.CartanInclusionReal

/-! Coordinate rotations of the real signature space as actual elements
of the complexified compact tangent algebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

local notation "L₁" => CompactRowIndex E I
local notation "L₂" => CompactRowIndex F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K
open Module SectionSeven.Axes SectionSeven.Axes.RealFrame RationalComodule
open Langlands.LinearAlgebraicGroups
variable {n c : ℕ}
  (f : RealFrame (CompactRowIndex E I) (CompactRowIndex F K) n c)
local notation "J" => OrthogonalCompactIndex E I F K
local notation "S₀" => orthogonalSignatureMatrix E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔱" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

def signatureRealCompactMatrix : 𝔱 →ₗ[ℂ] Matrix J J ℂ where
  toFun t := ((Φ) (P.inclusion t)).val
  map_add' t u := by rw [map_add,map_add]; rfl
  map_smul' z t := by rw [map_smul,map_smul]; rfl

theorem signatureRealCompactMatrix_injective :
    Function.Injective (signatureRealCompactMatrix P) :=
  fun _ _ h ↦ P.injective_inclusion ((Φ).injective (Subtype.ext h))

include hθ in
theorem signatureRealCompactMatrix_properties (t : 𝔱) :
    (signatureRealCompactMatrix P t).transpose = -signatureRealCompactMatrix P t ∧
      ∀ i j, (color) i ≠ (color) j → signatureRealCompactMatrix P t i j = 0 := by
  have ht : P.inclusion t ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨t,rfl⟩
  have h := (cartan_compact_iff_complexTheta_fixed P _).mp ht
  change complexificationLieEquiv P.theta (P.inclusion t) = _ at h
  rw [hθ] at h
  have he := congrArg (fun z ↦ ((Φ) z).val) h
  rw [signatureComplexificationEquiv_cartan] at he
  constructor
  · rw [orthogonalSignatureCartan_eq_neg_transpose,neg_eq_iff_eq_neg] at he
    exact he
  rw [orthogonalSignatureCartan_val,orthogonalSignatureMatrix_conjugation,
    matrixTheta_eq_self_iff] at he
  exact he

include hθ in
theorem signature_skewUnit_tangent {i j : J} (h : (color) i = (color) j) :
    ∃ t : 𝔱, signatureRealCompactMatrix P t = skewUnit i j := by
  have hf : (S₀) * skewUnit i j * (S₀) = skewUnit i j := by
    rw [orthogonalSignatureMatrix_conjugation,matrixTheta_eq_self_iff]
    exact skewUnit_support (color) h
  have hm : skewUnit i j ∈ skewAdjointMatricesLieSubalgebra (S₀) := by
    rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule]
    change (skewUnit i j).transpose * (S₀) = (S₀) * (-skewUnit i j)
    rw [skewUnit_transpose,neg_mul,mul_neg]
    have hh := congrArg (fun M ↦ M * (S₀)) hf
    rw [mul_assoc ((S₀) * _) _ _,orthogonalSignatureMatrix_square,mul_one] at hh
    exact congrArg Neg.neg hh.symm
  let X := (Φ).symm ⟨_,hm⟩
  have hx : (Φ) X = ⟨_,hm⟩ := (Φ).apply_symm_apply _
  have hk : X ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed]
    change complexificationLieEquiv P.theta X = X
    apply (Φ).injective
    change (Φ) (complexificationLieEquiv P.theta X) = (Φ) X
    rw [hθ,signatureComplexificationEquiv_cartan,hx]
    apply Subtype.ext
    rw [orthogonalSignatureCartan_val]
    exact hf
  rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)] at hk
  obtain ⟨t,ht⟩ := hk
  exact ⟨t,congrArg Subtype.val ((congrArg (Φ) ht).trans hx)⟩

private theorem row_color_eq (i : J) : (color) i = RealFrame.side i := by
  cases i <;> rfl

def signaturePlane (i : SpinPlanes n c) : 𝔱 :=
  (signature_skewUnit_tangent P hθ (i := f.axis (planeStart i)) (j := f.axis (planeEnd i))
    (by rw [row_color_eq,row_color_eq]; exact f.plane_side i)).choose

theorem signaturePlane_matrix (i : SpinPlanes n c) :
    signatureRealCompactMatrix P (signaturePlane P hθ f i) =
      skewUnit (f.axis (planeStart i)) (f.axis (planeEnd i)) :=
  (signature_skewUnit_tangent P hθ (i := f.axis (planeStart i)) (j := f.axis (planeEnd i))
    (by rw [row_color_eq,row_color_eq]; exact f.plane_side i)).choose_spec

theorem signaturePlane_span : Submodule.span ℂ (Set.range (signaturePlane P hθ f)) = ⊤ := by
  refine span_of_skewUnits (signatureRealCompactMatrix P) (signatureRealCompactMatrix_injective P)
    (color) (fun v ↦ (signatureRealCompactMatrix_properties P hθ v).1)
    (fun v ↦ (signatureRealCompactMatrix_properties P hθ v).2) _ ?_
  intro i j h e
  rw [row_color_eq,row_color_eq] at h
  obtain ⟨p,rfl,rfl⟩ := f.plane_onto h e
  exact ⟨p,signaturePlane_matrix P hθ f p⟩

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]

theorem signaturePlane_real (hr : P.AdjointDefinedOverReal) (p : SpinPlanes n c) :
    (CoordinateConjugation.complexification A).tangent (signaturePlane P hθ f p) =
      signaturePlane P hθ f p := by
  apply P.injective_inclusion
  rw [← ABPTV.InvariantDifferentials.inclusion_real P hr]
  apply (Φ).injective
  apply Subtype.ext
  ext i j
  have he : ((Φ) (P.inclusion (signaturePlane P hθ f p))).val = _ :=
    signaturePlane_matrix P hθ f p
  change ((Φ) (complexificationConjugation (g₀) (P.inclusion (signaturePlane P hθ f p)))).val i j =
    ((Φ) (P.inclusion (signaturePlane P hθ f p))).val i j
  rw [signature_real_entry,he]
  simp [skewUnit,Matrix.single_apply]

end ClassicalFPP.SectionSix
