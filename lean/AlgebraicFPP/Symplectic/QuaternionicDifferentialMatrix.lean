import AlgebraicFPP.Symplectic.QuaternionicCentralizerPoint

/-! Differentiating a regular family in the defining representation. -/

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

namespace CompactMatrices
variable {w : Fin p ⊕ Fin q → ℝ} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B)
  [Q.ambientPair.Presentation]

local notation "Pt[" C "]" => WithConv (C →ₐ[ℂ] ℂ)

open Langlands.LinearAlgebraicGroups

/-- The differential of the defining matrix recovers the compact inclusion. -/
theorem matrix_tangent (t₀ : AlgebraicGroupLieAlgebra ℂ (R[p,q])) :
    (E[p,q] ((P[p,q]).inclusion t₀)).val = (F[p,q]).map (tangentFunctional (R[p,q]) t₀) := by
  refine (quaternionicCompactProductDefining_differential p q t₀).symm.trans ?_
  rw [← quaternionicCompactProductDefining_coefficients]
  rfl

variable {S : Type} [CommRing S] [HopfAlgebra ℂ S]

theorem matrix_tangent_map (f : (R[p,q]) →ₐc[ℂ] S) (t₀ : AlgebraicGroupLieAlgebra ℂ S) :
    (E[p,q] ((P[p,q]).inclusion (coordinateTangentMap (A := R[p,q]) f t₀))).val =
      ((F[p,q]).map f).map (tangentFunctional S t₀) := by
  rw [matrix_tangent,coordinateTangentMap_functional]
  rfl

theorem leviMatrix_tangent_map (f : B →ₐc[ℂ] S) (t₀ : AlgebraicGroupLieAlgebra ℂ S) :
    (E[p,q] (Q.leviPair.inclusion (coordinateTangentMap f t₀)).val).val =
      (((F[p,q]).map Q.restriction).map f).map (tangentFunctional S t₀) := by
  rw [levi_tangent_inclusion,matrix_tangent,coordinateTangentMap_functional,
    coordinateTangentMap_functional]
  rfl

end CompactMatrices
end ClassicalFPP.SectionFive
