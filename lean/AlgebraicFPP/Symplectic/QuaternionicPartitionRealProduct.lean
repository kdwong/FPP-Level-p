import AlgebraicFPP.Symplectic.ProductRealIdentification
import AlgebraicFPP.Symplectic.QuaternionicPartitionDifferential
import AlgebraicFPP.Symplectic.QuaternionicPartitionRealLie
import AlgebraicFPP.Symplectic.LeviProductCoordinates
import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionFourSemilinearProduct
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.CoordinateConjugationTransport

/-! The compact and infinitesimal real structures on the product Levi. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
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
open ClassicalFPP.SectionThree
local notation "ρ[" a "," b "]" => originalQuaternionicSymplecticCartanPair_real a b
local notation "Γ₁" => quaternionicRealStructure r t
local notation "Γ₂" => V.leviPairConjugation (ρ[u,v])
local notation "Γ" => Q.leviPairConjugation (ρ[p,q])
local notation "δ₀" => Q.compactLeviCoordinateConjugation (ρ[p,q])
local notation "δ₂" => V.compactLeviCoordinateConjugation (ρ[u,v])
local notation "δ₃" => CoordinateConjugation.transport φ (δ₀)
local notation "κ" => semilinearProdCongr (Γ₁).lie (Γ₂).lie

local instance (priority := high) pointBialgebra (D : Type)
    [CommRing D] [HopfAlgebra ℝ D] : Bialgebra ℂ (ℂ ⊗[ℝ] D) :=
  (inferInstance : HopfAlgebra ℂ (ℂ ⊗[ℝ] D)).toBialgebra

set_option maxHeartbeats 1940000 in
include h in
/-- Real conjugation on the product is componentwise on the two groups of points. -/
theorem product_real_point (a : T[r,t]) (b : Pt[C₀]) :
    (δ₃).point ((π₀).symm (a,b)) =
      (π₀).symm ((δ[r,t]).point a,(δ₂).point b) := by
  let k := (π₀).symm (a,b)
  have hk : (π₀) k = (a,b) := (π₀).apply_symm_apply _
  have he := coordinatePoint_transport (B := B) (C := S₀) φ (δ₀) k
  have hc : blocks d.equiv ℂ (star (leviMatrix Q ((ι) k)⁻¹)) =
      star (blocks d.equiv ℂ (leviMatrix Q ((ι) k)⁻¹)) := rfl
  apply product_injective (r := r) (t := t) (V := V)
  rw [MulEquiv.apply_symm_apply]
  dsimp only
  rw [← h ((δ₃).point k),← he,leviMatrix_conjugation,hc,d.inverse_blocks h k,hk]
  dsimp only
  rw [star_diagonal_blocks,matrix_conjugation,leviMatrix_conjugation]

theorem product_real_lie (a : G[r,t] × V.l) :
    d.levi hQ hV ((κ) a) = (Γ).lie (d.levi hQ hV a) :=
  d.levi_conjugate hQ hV a.1 a.2

/-- The actual compact coordinate isomorphism and the Lie sum
identify both factors as real Harish–Chandra pairs. -/
def real_product (h' : d.IsProduct (Q := Q) (V := V) φ) :
    LeviProductCoordinates (Γ) (Γ₁) (Γ₂) :=
  LeviProductCoordinates.of_identification (A₁ := K[r,t]) (A₂ := A)
    (P := Q.leviPair) (P₁ := W₁) (P₂ := W₂) (Γ) (Γ₁) (Γ₂) φ (d.levi hQ hV)
    (d.product_identifies hQ hV h') (d.product_real_lie hQ hV) (d.product_real_point h')

end AxisPartition
end ClassicalFPP.SectionFive
