import AlgebraicFPP.Symplectic.QuaternionicRowSwapTangent
import ClassicalFPP.SectionFiveQuaternionicProductPointBlocks

/-! The adjoint action of every algebraic compact point in the transposed signature. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour ClassicalFPP.SectionTen
open scoped TensorProduct Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.RowSwap

attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "I[" p "," q "]" => Fin p ⊕ Fin q
local notation "Idx[" p "," q "]" => (I[p,q]) ⊕ (I[p,q])
local notation "ε[" p "," q "]" => signaturePlaneSign (Fin p) (Fin q)
local notation "E[" p "," q "]" => quaternionicSymplecticComplexification (ε[p,q])
  (signaturePlaneSign_square _ _)
local notation "g[" p "," q "]" => quaternionicSymplecticRealLie (ε[p,q])
local notation "G[" p "," q "]" => ℂ ⊗[ℝ] g[p,q]
local notation "e" => Equiv.sumComm (Fin q) (Fin p)
local notation "σ" => symplecticCoordinateReindex (S := ℂ) (e)

open WithConv RationalComodule Langlands.ClassicalAndExceptionalGroups
local notation "B[" p "]" => quaternionicCompactCoordinateAlgebra p
local notation "A[" p "," q "]" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "C[" p "," q "]" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)
local notation "Φ" => coordinateSwap (B[p]) (B[q])

local notation "Pts[" p "," q "]" => WithConv ((A[p,q]) →ₐ[ℂ] ℂ)
local notation "P[" p "," q "]" => quaternionicCompactProductPoints p q
local notation "D[" p "," q "]" => quaternionicCompactOriginalAdjoint p q
private local instance (i j : ℕ) : Group (Pts[i,j]) :=
  AlgHom.convGroup (R := ℂ) (A := A[i,j]) (C := ℂ)

theorem point (k : Pts[q,p]) :
    symplecticReindex (e) ((P[q,p]) k) =
      (P[p,q]) (toConv (k.ofConv.comp (Φ).toBialgHom.toAlgHom)) := by
  apply Subtype.ext
  let l := toConv (k.ofConv.comp (Φ).toBialgHom.toAlgHom)
  change (σ) ((P[q,p]) k).val = ((P[p,q]) l).val
  have h₁ := quaternionicCompactProductPoints_blocks q p k
  have h₂ := quaternionicCompactProductPoints_blocks p q l
  dsimp only [l] at h₂
  dsimp only at h₁
  rw [coordinateSwap_point_left,coordinateSwap_point_right] at h₂
  rw [← (C[q,p]).symm_apply_apply ((P[q,p]) k).val,h₁,blocks]
  exact congrArg (C[p,q]).symm h₂.symm |>.trans ((C[p,q]).symm_apply_apply _)

theorem adjoint (k : Pts[q,p]) (X : G[q,p]) :
    lie p q (atPoint k.ofConv (D[q,p]) X) =
      atPoint (k.ofConv.comp (Φ).toBialgHom.toAlgHom) (D[p,q]) (lie p q X) := by
  let l := toConv (k.ofConv.comp (Φ).toBialgHom.toAlgHom)
  have hk : (σ) ((P[q,p]) k).val = ((P[p,q]) l).val :=
    congrArg Subtype.val (point p q k)
  have hi : (σ) ((P[q,p]) k⁻¹).val = ((P[p,q]) l⁻¹).val := by
    change (symplecticReindex (e) ((P[q,p]) k⁻¹)).val = _
    rw [map_inv,map_inv,point,map_inv] <;> rfl
  apply (E[p,q]).injective
  apply Subtype.ext
  change ((E[p,q]) (lie p q (atPoint k.ofConv (D[q,p]) X))).val =
    ((E[p,q]) (atPoint l.ofConv (D[p,q]) (lie p q X))).val
  rw [matrix,quaternionicCompactOriginalAdjoint_atPoint q p k,
    quaternionicCompactOriginalAdjoint_atPoint p q l,map_mul,map_mul,hk,hi,matrix]

end ClassicalFPP.SectionFive.RowSwap
