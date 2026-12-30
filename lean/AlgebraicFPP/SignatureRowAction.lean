import SharedGK.Modules.Basic
import AlgebraicFPP.SignaturePlaneAction
import AlgebraicFPP.SpinPlaneEquivalence
import ClassicalFPP.RationalCompactGKModule

/-! The compact Lie action on the two spin rows of a signature space.
Here the compact Lie algebra is the fixed algebra of the given Cartan
involution. -/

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
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (F₁ : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
  (F₂ : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (ε δ : ℂ)

def signatureCompactMatrix : P.k →ₗ⁅ℂ⁆ Matrix J J ℂ where
  toFun x := ((Φ) x.val).val
  map_add' x y := by
    change ((Φ) (x.val + y.val)).val = _
    rw [map_add]
    rfl
  map_smul' t x := by
    change ((Φ) (t • x.val)).val = _
    rw [map_smul]
    rfl
  map_lie' := by
    intro x y
    change ((Φ) ⁅x.val,y.val⁆).val = _
    rw [(Φ).map_lie]
    rfl

def signatureCompactPlane (p : SpinPlanes n c) : P.k :=
  P.compactTangentEquiv.symm (signaturePlane P hθ f p)

theorem signatureCompactMatrix_eq (x : P.k) : signatureCompactMatrix P x =
    signatureRealCompactMatrix P (P.compactTangentEquiv x) := by
  change ((Φ) x.val).val = ((Φ) (P.inclusion (P.compactTangentEquiv x))).val
  rw [P.compactTangentEquiv_inclusion]

include hθ in
theorem signatureCompactMatrix_skew (x : P.k) :
    (signatureCompactMatrix P x).transpose = -signatureCompactMatrix P x := by
  rw [signatureCompactMatrix_eq]
  exact (signatureRealCompactMatrix_properties P hθ _).1

include hθ in
theorem signatureCompactMatrix_rows (x : P.k) :
    PreservesRows RealFrame.side (signatureCompactMatrix P x) := by
  rw [signatureCompactMatrix_eq]
  intro i j h
  apply (signatureRealCompactMatrix_properties P hθ _).2 i j
  cases i <;> cases j <;> exact h

theorem signatureCompactMatrix_plane (p : SpinPlanes n c) :
    signatureCompactMatrix P (signatureCompactPlane P hθ f p) =
      skewUnit (f.axis (planeStart p)) (f.axis (planeEnd p)) := by
  rw [signatureCompactMatrix_eq,signatureCompactPlane,LieEquiv.apply_symm_apply,
    signaturePlane_matrix]

def signatureLargeSpin : P.k →ₗ⁅ℂ⁆ End ℂ (spinRow F₁ ε) :=
  frameLieAction F₁ (signatureCompactMatrix P) (signatureCompactMatrix_skew P hθ)
    (signatureCompactMatrix_rows P hθ) _ f.large_full ε

def signatureSmallSpin : P.k →ₗ⁅ℂ⁆ End ℂ (spinRow F₂ δ) :=
  frameLieAction F₂ (signatureCompactMatrix P) (signatureCompactMatrix_skew P hθ)
    (signatureCompactMatrix_rows P hθ) _ f.small_full δ

def signatureSpinAction : P.k →ₗ⁅ℂ⁆ End ℂ ((spinRow F₁ ε) ⊗[ℂ] (spinRow F₂ δ)) :=
  tensorAction (signatureLargeSpin P hθ f F₁ ε) (signatureSmallSpin P hθ f F₂ δ)

theorem signatureLargeSpin_plane (p : SpinPlanes n c) :
    signatureLargeSpin P hθ f F₁ ε (signatureCompactPlane P hθ f p) =
      firstGenerator (rowGenerator F₁ ε) p :=
  large_plane_action F₁ f (signatureCompactMatrix P) (signatureCompactMatrix_skew P hθ)
    (signatureCompactMatrix_rows P hθ) (signatureCompactPlane P hθ f)
    (signatureCompactMatrix_plane P hθ f) ε p

theorem signatureSmallSpin_plane (p : SpinPlanes n c) :
    signatureSmallSpin P hθ f F₂ δ (signatureCompactPlane P hθ f p) =
      secondGenerator (rowGenerator F₂ δ) p :=
  small_plane_action f (signatureCompactMatrix P) (signatureCompactMatrix_skew P hθ)
    (signatureCompactMatrix_rows P hθ) (signatureCompactPlane P hθ f)
    (signatureCompactMatrix_plane P hθ f) F₂ δ p

theorem signatureSpinAction_plane (p : SpinPlanes n c) :
    signatureSpinAction P hθ f F₁ F₂ ε δ (signatureCompactPlane P hθ f p) =
      pairGenerator (firstGenerator (rowGenerator F₁ ε)) (secondGenerator (rowGenerator F₂ δ)) p :=
  tensorAction_planes _ _ (signatureLargeSpin_plane P hθ f F₁ ε)
    (signatureSmallSpin_plane P hθ f F₂ δ) p

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem signature_spin_type {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (a : RationalRepresentation A Y)
    (e : Y ≃ₗ[ℂ] Dual ℂ ((spinRow F₁ ε) ⊗[ℂ] (spinRow F₂ δ)))
    (he : ∀ x y, e (P.compactRationalAction a x y) =
      oppositeDual (signatureSpinAction P hθ f F₁ F₂ ε δ) x (e y)) :
    DualPlaneType (signaturePlane P hθ f) a
      ((firstRow c F₁ ε).tprod (secondRow n F₂ δ)) := by
  refine dualPlaneType_of_equivalence _ _ (signatureSpinAction P hθ f F₁ F₂ ε δ)
    (derivative_spin_rows F₁ F₂ ε δ) (signatureSpinAction_plane P hθ f F₁ F₂ ε δ) e ?_
  intro p v
  rw [← he]
  change _ = e (CompactFactor.infinitesimal a
    (P.compactTangentEquiv (P.compactTangentEquiv.symm (signaturePlane P hθ f p))) v)
  rw [LieEquiv.apply_symm_apply]

end ClassicalFPP.SectionSix
