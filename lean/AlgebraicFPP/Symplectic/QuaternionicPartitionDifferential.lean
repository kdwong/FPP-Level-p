import AlgebraicFPP.Symplectic.QuaternionicPartitionAdjoint
import AlgebraicFPP.Symplectic.QuaternionicDifferentialMatrix
import ClassicalFPP.SectionTenPairIdentification

/-! Compatibility with the compact differential, including the centre of the Levi. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "g[" a "," b "]" => quaternionicSymplecticRealLie (ε[a,b])
local notation "G[" a "," b "]" => ℂ ⊗[ℝ] (g[a,b])
local notation "P[" a "," b "]" => originalQuaternionicSymplecticCartanPair a b
local notation "E[" a "," b "]" => quaternionicSymplecticComplexification (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "H[" a "," b "]" => quaternionicDiagonalGrading (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "K[" a "," b "]" => quaternionicCompactProductCoordinateAlgebra a b
local notation "R[" a "," b "]" => ℂ ⊗[ℝ] (K[a,b])
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance
open WithConv RationalComodule Langlands.ClassicalAndExceptionalGroups
local notation "L[" a "]" => quaternionicCompactCoordinateAlgebra a
local notation "F[" a "," b "]" => quaternionicCompactProductMatrix a b
local notation "k[" a "," b "]" => quaternionicCompactProductPoints a b
local notation "T[" a "," b "]" => WithConv ((R[a,b]) →ₐ[ℂ] ℂ)
local notation "π[" a "," b "]" => productPointEquiv L[a] L[b]
local notation "O[" a "," b "]" => quaternionicCompactBlockCoordinates (Fin a) (Fin b)
local notation "δ[" a "," b "]" => CoordinateConjugation.complexification (K[a,b])

namespace AxisPartition
open CompactMatrices
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {w : Fin p ⊕ Fin q → ℝ} {z : Fin u ⊕ Fin v → ℝ} (d : AxisPartition e w z)
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  [Q.ambientPair.Presentation]
  {V : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair u v) (ℂ ⊗[ℝ] A)}
  [V.ambientPair.Presentation]
variable (hQ : Q.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square _ _) w)
  (hV : V.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin u) (Fin v)) (signaturePlaneSign_square _ _) z)

local notation "Pt[" C "]" => WithConv (C →ₐ[ℂ] ℂ)
local notation "C₀" => ℂ ⊗[ℝ] A
local notation "S₀" => ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A)
local notation "π₀" => productPointEquiv (K[r,t]) A
local notation "i₁" => productCoordinateInl (K[r,t]) A
local notation "i₂" => productCoordinateInr (K[r,t]) A
local notation "W₁" => (P[r,t]).pairCoordinates
local notation "W₂" => V.leviPair
local notation "W₀" => productPairCoordinates (A₁ := K[r,t]) (A₂ := A) (W₁) (W₂)
variable {φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (quaternionicCompactProductCoordinateAlgebra r t ⊗[ℝ] A))}
  (h : d.IsProduct (Q := Q) (V := V) φ)
local notation "ι" => pointPullback (k := ℂ) (C := B)
  (D := S₀) (F := ℂ) φ.toBialgHom

open Langlands.LinearAlgebraicGroups

include h in
theorem universal_matrix :
    blocks d.equiv (S₀) (((F[p,q]).map Q.restriction).map φ) =
      fromBlocks ((F[r,t]).map (i₁)) 0 0 (((F[u,v]).map V.restriction).map (i₂)) := by
  have hs : AlgebraicPointsSeparate (S₀) := (inferInstance : (W₀).Presentation).separates
  ext i j
  apply hs
  intro k
  have he := h (toConv k)
  rw [leviMatrix_eval,blocks_map,matrix_eval,leviMatrix_eval] at he
  have hm := map_diagonal_blocks (⇑k) (show k 0 = 0 from k.map_zero)
    ((F[r,t]).map (i₁)) (((F[u,v]).map V.restriction).map (i₂))
  exact congrFun (congrFun (he.trans hm.symm) i) j

include h in
theorem product_tangent (τ : AlgebraicGroupLieAlgebra ℂ (S₀)) :
    d.levi hQ hV ((W₀).inclusion τ) =
      Q.leviPair.inclusion (coordinateTangentMap (A := B) (B := S₀) φ.toBialgHom τ) := by
  change d.levi hQ hV
    ((P[r,t]).inclusion (coordinateTangentMap (A := R[r,t]) (B := S₀) (i₁) τ),
      V.leviPair.inclusion (coordinateTangentMap (A := C₀) (B := S₀) (i₂) τ)) = _
  apply Subtype.ext
  apply (E[p,q]).injective
  apply Subtype.ext
  apply (blocks d.equiv ℂ).injective
  change blocks d.equiv ℂ (E[p,q] (d.levi hQ hV
      ((P[r,t]).inclusion (coordinateTangentMap (A := R[r,t]) (B := S₀) (i₁) τ),
       V.leviPair.inclusion (coordinateTangentMap (A := C₀) (B := S₀) (i₂) τ))).val).val =
    blocks d.equiv ℂ (E[p,q] (Q.leviPair.inclusion
      (coordinateTangentMap (A := B) (B := S₀) φ.toBialgHom τ)).val).val
  refine (d.levi_blocks hQ hV _ _).trans ?_
  have h₁ := matrix_tangent_map (p := r) (q := t) (S := S₀) (i₁) τ
  have h₂ := leviMatrix_tangent_map V (S := S₀) (i₂) τ
  have h₀ := leviMatrix_tangent_map Q (S := S₀) φ.toBialgHom τ
  let T := tangentFunctional (S₀) τ
  have h₃ := congrArg₂ (fun a : M[r,t,ℂ] ↦ fun b : M[u,v,ℂ] ↦ fromBlocks a 0 0 b) h₁ h₂
  have h₄ := map_diagonal_blocks (⇑T) (show T 0 = 0 from T.map_zero)
    ((F[r,t]).map (i₁)) (((F[u,v]).map V.restriction).map (i₂))
  have h₅ := congrArg (fun X ↦ Matrix.map X T) (d.universal_matrix h)
  exact (h₃.trans h₄.symm).trans (h₅.symm.trans (congrArg (blocks d.equiv ℂ) h₀.symm))

include h in
/-- The Lie and Hopf isomorphisms identify the actual Harish–Chandra pairs. -/
theorem product_identifies :
    SectionTen.Identifies Q.leviPair (W₀) φ (d.levi hQ hV) :=
  ⟨d.product_tangent hQ hV h,d.product_adjoint hQ hV h⟩

end AxisPartition
end ClassicalFPP.SectionFive
