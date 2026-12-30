import AlgebraicFPP.Symplectic.QuaternionicPartitionLie
import ClassicalFPP.ParabolicPairConjugation
import ClassicalFPP.SectionFiveQuaternionicComplexification

/-! Restriction of the quaternionic real form to the two summands. -/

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

namespace AxisPartition
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {w : Fin p ⊕ Fin q → ℝ} {z : Fin u ⊕ Fin v → ℝ} (d : AxisPartition e w z)
variable {B C : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  {V : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair u v) C}
variable (hQ : Q.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square _ _) w)
  (hV : V.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin u) (Fin v)) (signaturePlaneSign_square _ _) z)

local notation "σ[" a "," b "]" => complexificationConjugation (g[a,b])

theorem conjugate_matrix (x : G[p,q]) :
    (E[p,q] (σ[p,q] x)).val =
      -(signature (ε[p,q])) * star (E[p,q] x).val * signature (ε[p,q]) := by
  rw [quaternionicSymplecticComplexification_conjugation]
  let D := (doubledRealForm (diagonal (ε[p,q]))).map (algebraMap ℝ ℂ)
  change -D * star (E[p,q] x).val * D = _
  have h : D = signature (ε[p,q]) := quaternionicSignatureForm_complex _
  rw [h]

theorem join_conjugate (x : G[r,t]) (y : G[u,v]) :
    d.join (σ[r,t] x,σ[u,v] y) = σ[p,q] (d.join (x,y)) := by
  apply (E[p,q]).injective
  change (E[p,q]) (d.join (σ[r,t] x,σ[u,v] y)) = (E[p,q]) (σ[p,q] (d.join (x,y)))
  apply Subtype.ext
  apply (blocks d.equiv ℂ).injective
  rw [d.join_blocks,conjugate_matrix,conjugate_matrix,conjugate_matrix]
  exact (d.signs.conjugation (d.join_blocks x y)).symm

theorem levi_conjugate (x : G[r,t]) (y : V.l) :
    d.levi hQ hV (σ[r,t] x,V.leviConjugation y) =
      Q.leviConjugation (d.levi hQ hV (x,y)) :=
  Subtype.ext (d.join_conjugate x y.val)

end AxisPartition
end ClassicalFPP.SectionFive
