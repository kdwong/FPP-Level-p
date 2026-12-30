import SharedGK.Modules.Basic
import AlgebraicFPP.SignaturePlaneTangent
import AlgebraicFPP.SignatureRealTensor
import AlgebraicFPP.SpinRealFrameAction
import AlgebraicFPP.RealOneParameterAction

/-! The adjoint differential on the actual noncompact summand in
either order of the real orthogonal factors. -/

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
open CompactFactor Variation
local notation "Tensor₀" => (Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)
local notation "J₀" => signatureRealTensor P hθ f.rectangle

theorem signatureFrame_entry (i : Fin n) (j : Fin c) :
    ((Φ) ((J₀) (pairedBasis n c (i,j))).val).val =
      symmetricUnit (f.axis (.inl i)) (f.axis (.inr j)) := by
  rw [signatureRectangle_matrix P hθ,signatureRealTensor_rectangle]
  cases f <;> ext (r | r) (s | s) <;>
    simp [RealFrame.axis,RealFrame.rectangle,symmetricUnit,Matrix.fromBlocks,
      Matrix.single_apply,and_comm]

theorem signatureFrame_lie (p : SpinPlanes n c) (w : Tensor₀) :
    ((J₀) (vectorPairGenerator n c p w)).val =
      ⁅P.inclusion (signaturePlane P hθ f p),((J₀) w).val⁆ := by
  let T : (Tensor₀) →ₗ[ℂ] Matrix J J ℂ :=
    { toFun := fun v ↦ ((Φ) ((J₀) v).val).val
      map_add' := fun v u ↦ by
        rw [map_add,Submodule.coe_add,map_add]
        rfl
      map_smul' := fun z v ↦ by
        rw [map_smul,Submodule.coe_smul,map_smul]
        rfl }
  apply (Φ).injective
  rw [(Φ).toLieHom.map_lie]
  apply Subtype.ext
  change T (vectorPairGenerator n c p w) =
      ⁅signatureRealCompactMatrix P (signaturePlane P hθ f p), T w⁆
  rw [signaturePlane_matrix]
  exact realFrame_action f T (signatureFrame_entry P hθ f) p w

theorem signatureFrame_derivative (p : SpinPlanes n c) (w : Tensor₀) :
    Derivative (fun t ↦ ((J₀) (((largeRow n c).tprod (smallRow n c)) (spinRotation p t) w)).val)
      (infinitesimal P.adjoint (signaturePlane P hθ f p) ((J₀) w).val) := by
  have hd : infinitesimal P.adjoint (signaturePlane P hθ f p) ((J₀) w).val =
      ⁅P.inclusion (signaturePlane P hθ f p),((J₀) w).val⁆ :=
    P.adjoint_differential _ _
  rw [hd,← signatureFrame_lie]
  exact (((derivative_largeRow n c).tensor (derivative_smallRow n c)) p w).linear
    (P.p.subtype.comp (J₀).toLinearMap)

end ClassicalFPP.SectionSix
