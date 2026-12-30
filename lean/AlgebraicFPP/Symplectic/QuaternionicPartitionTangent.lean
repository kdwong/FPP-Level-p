import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicPartitionAxes
import AlgebraicFPP.Symplectic.QuaternionicFactorAxes
import AlgebraicFPP.Symplectic.CompactFactorTangent

/-! The tangent maps of a decomposition of the cut Levi on all compact axes. -/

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
local notation "b[" a "," b "]" => originalQuaternionicCompactCartanBasis a b
local notation "x[" a "," b "]" => fun i ↦ (b[a,b] i).val.val

namespace AxisPartition
open ClassicalFPP.SectionThree.CompactFactors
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

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

/-- The Lie inclusion and the compatibility of the group map with
the differential determine both projections on the compact Cartan. -/
theorem factor_axes (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A)))
    (h : SectionTen.Identifies Q.leviPair
      (productPairCoordinates (P[r,t]).pairCoordinates V.leviPair) φ (d.levi hQ hV)) :
    FactorAxes (A := A) C e φ := by
  let T := fun i ↦ C.tangent (b[p,q] i)
  have ht (i : I[p,q]) :
      d.join ((P[r,t]).inclusion (SectionThree.CompactFactors.first φ (T i)),(V.leviPair.inclusion (SectionThree.CompactFactors.second φ (T i))).val) =
        (x[p,q]) i :=
    (congrArg Subtype.val (tangent_pair h (T i))).trans (C.tangent_eq (b[p,q] i))
  have he (i : I[r,t]) := d.join_injective ((ht (e i)).trans (d.first_axis i).symm)
  constructor
  · intro i
    refine (compactTangentEquiv (P[r,t])).injective
      (Eq.trans ?_ ((compactTangentEquiv (P[r,t])).apply_symm_apply _).symm)
    exact Subtype.ext (congrArg Prod.fst (he i))
  · intro i
    apply (inferInstance : V.leviPair.Presentation).injective
    rw [map_zero]
    exact Subtype.ext (congrArg Prod.snd (he i))
  · intro i hi
    refine (d.outside hi).elim fun a ha ↦ ?_
    have hm := d.join_injective ((ht i).trans ha.symm)
    apply (P[r,t]).injective_inclusion
    rw [map_zero]
    exact congrArg Prod.fst hm

end AxisPartition
end ClassicalFPP.SectionFive
