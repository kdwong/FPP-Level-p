import AlgebraicFPP.SignatureRowAction
import ClassicalFPP.SectionSixRealCompactCartan

/-! In the original real coordinates each compact Cartan basis element
is $\sqrt{-1}$ times an oriented coordinate plane. -/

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
variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
variable (D : CompactWeightData P) (hD : D.h = signatureStandardCompactCartan E I F K P)
local notation "weightBasis" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "chosen" => signatureChosenCompactCartanEquiv E I F K P D hθ hD

def signaturePlaneStart (E F : Type) {I K : Type} :
    I ⊕ K → OrthogonalCompactIndex E I F K
  | .inl i => .inl (.inr (.inr i))
  | .inr j => .inr (.inr (.inr j))

def signaturePlaneEnd (E F : Type) {I K : Type} :
    I ⊕ K → OrthogonalCompactIndex E I F K
  | .inl i => .inl (.inr (.inl i))
  | .inr j => .inr (.inr (.inl j))

theorem signatureRotationMatrix_unit (i : I ⊕ K) :
    (signatureRotationMatrix E I F K (fun j ↦ if i = .inl j then 1 else 0)
      (fun j ↦ if i = .inr j then 1 else 0)).map (algebraMap ℝ ℂ) =
      skewUnit (signaturePlaneStart E F i) (signaturePlaneEnd E F i) := by
  cases i <;> ext (a | a) (b | b) <;>
    rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [signatureRotationMatrix,compactRowRotation,compactPairRotation,Matrix.fromBlocks,
      Matrix.map_apply,Matrix.diagonal_apply,skewUnit,Matrix.single_apply,
      signaturePlaneStart,signaturePlaneEnd] <;> split_ifs <;> norm_num <;> grind

def signatureToralUnit (i : I ⊕ K) : D.h :=
  (chosen).symm (fun j ↦ ((if i = j then 1 else 0 : ℝ) : ℂ))

theorem signatureToralUnit_eval (i j : I ⊕ K) :
    (weightBasis) j (signatureToralUnit P hθ D hD i) = if i = j then 1 else 0 := by
  rw [signatureChosenCompactDualBasis_apply]
  change (chosen) ((chosen).symm _) j = _
  rw [LinearEquiv.apply_symm_apply]
  split <;> simp

theorem signatureToralUnit_matrix (i : I ⊕ K) :
    signatureCompactMatrix P (signatureToralUnit P hθ D hD i).val =
      Complex.I • skewUnit (signaturePlaneStart E F i) (signaturePlaneEnd E F i) := by
  change ((Φ) (signatureCompactCartanAmbient E I F K P D ((chosen).symm
    (fun j ↦ ((if i = j then 1 else 0 : ℝ) : ℂ))))).val = _
  rw [signature_compact_real_coordinates_ambient E I F K P hθ D hD
    (fun j ↦ if i = j then 1 else 0),signatureComplexificationEquiv_tmul_val]
  exact congrArg (fun M ↦ Complex.I • M) (signatureRotationMatrix_unit (E := E) (F := F) i)

theorem signatureToralPlane_exists (i : I ⊕ K) :
    ∃ p : SpinPlanes n c, f.axis (planeStart p) = signaturePlaneStart E F i ∧
      f.axis (planeEnd p) = signaturePlaneEnd E F i := by
  apply f.plane_onto
  · cases i <;> rfl
  · cases i <;> simp [signaturePlaneStart,signaturePlaneEnd]

def signatureToralPlane (i : I ⊕ K) : SpinPlanes n c :=
  (signatureToralPlane_exists f i).choose

theorem signatureToralUnit_plane (i : I ⊕ K) :
    (signatureToralUnit P hθ D hD i).val =
      Complex.I • signatureCompactPlane P hθ f (signatureToralPlane f i) := by
  have hi : Function.Injective (signatureCompactMatrix P) := by
    intro x y h
    exact Subtype.ext ((Φ).injective (Subtype.ext h))
  apply hi
  rw [signatureToralUnit_matrix,map_smul,signatureCompactMatrix_plane,
    signatureToralPlane,(signatureToralPlane_exists f i).choose_spec.1,
    (signatureToralPlane_exists f i).choose_spec.2]

theorem signatureToralPlane_separate {i j : I ⊕ K} (h : i ≠ j) :
    planeStart (signatureToralPlane f i) ≠ planeStart (signatureToralPlane f j) ∧
      planeStart (signatureToralPlane f i) ≠ planeEnd (signatureToralPlane f j) := by
  have hi := (signatureToralPlane_exists f i).choose_spec
  have hj := (signatureToralPlane_exists f j).choose_spec
  unfold signatureToralPlane
  constructor <;> intro he
  · have he' := hi.1.symm.trans ((congrArg f.axis he).trans hj.1)
    cases i <;> cases j <;> simp [signaturePlaneStart] at he' <;>
      exact h (congrArg _ he')
  have he' := hi.1.symm.trans ((congrArg f.axis he).trans hj.2)
  cases i <;> cases j <;> simp [signaturePlaneStart,signaturePlaneEnd] at he'

end ClassicalFPP.SectionSix
