import AlgebraicFPP.Symplectic.QuaternionicPartitionIsomorphism

/-! Compatibility of the two coordinate isomorphisms with adjoint actions. -/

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

include h in
theorem inverse_blocks (a : Pt[S₀]) :
    blocks d.equiv ℂ (leviMatrix Q ((ι) a)⁻¹) =
      fromBlocks (matrix ((π₀) a).1⁻¹) 0 0 (leviMatrix V ((π₀) a).2⁻¹) := by
  have he := h a⁻¹
  rw [map_inv,map_inv,Prod.fst_inv,Prod.snd_inv] at he
  exact he

theorem adjoint_matrix (k : T[p,q]) (x : G[p,q]) :
    (E[p,q] (atPoint k.ofConv (P[p,q]).adjoint x)).val =
      matrix k * (E[p,q] x).val * matrix k⁻¹ :=
  quaternionicCompactOriginalAdjoint_atPoint p q k x

include h in
theorem product_adjoint (k : (S₀) →ₐ[ℂ] ℂ) (a : G[r,t] × V.l) :
    d.levi hQ hV (atPoint k (W₀).adjoint a) =
      atPoint (k.comp φ.toBialgHom.toAlgHom) Q.leviPair.adjoint (d.levi hQ hV a) := by
  rcases a with ⟨x,y⟩
  let b := toConv k
  rw [product_adjoint_atPoint (A := K[r,t]) (B := A) (W₁) (W₂)]
  change d.levi hQ hV
      (atPoint ((π₀) b).1.ofConv (P[r,t]).adjoint x,
        atPoint ((π₀) b).2.ofConv V.leviPair.adjoint y) =
    atPoint ((ι) b).ofConv Q.leviPair.adjoint (d.levi hQ hV (x,y))
  apply Subtype.ext
  apply (E[p,q]).injective
  apply Subtype.ext
  apply (blocks d.equiv ℂ).injective
  change blocks d.equiv ℂ (E[p,q] (d.levi hQ hV
      (atPoint ((π₀) b).1.ofConv (P[r,t]).adjoint x,
       atPoint ((π₀) b).2.ofConv V.leviPair.adjoint y)).val).val =
    blocks d.equiv ℂ (E[p,q] (atPoint ((ι) b).ofConv Q.leviPair.adjoint
      (d.levi hQ hV (x,y))).val).val
  rw [d.levi_blocks,adjoint_matrix,leviMatrix_adjoint,leviMatrix_adjoint,
    map_mul,map_mul,h b,d.levi_blocks,d.inverse_blocks h b,
    mul_diagonal_blocks,mul_diagonal_blocks]

end AxisPartition
end ClassicalFPP.SectionFive
