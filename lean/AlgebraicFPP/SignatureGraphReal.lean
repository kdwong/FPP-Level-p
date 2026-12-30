import AlgebraicFPP.SignatureGraphAxes
import AlgebraicFPP.GraphRescaling
import AlgebraicFPP.CartanInclusionReal
import ClassicalFPP.CartanEigenspaces

/-! Compact reality of the graph of the defining differential in
normalized paired coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven IsotropicRescaling
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "e₀" => Basis.ofEquivFun (coords)
local notation "len" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "M₀" => orthogonalPairingMatrix (opp)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "κ₁" => (CoordinateConjugation.complexification A₀).tangent

include hθ in
theorem signature_compact_conjugation (hr : P.AdjointDefinedOverReal)
    (t : AlgebraicGroupLieAlgebra ℂ (A)) :
    rescale (len) ((φ) (P.inclusion ((κ₁) t))).val =
      -(rescale (len) ((φ) (P.inclusion t)).val)ᴴ := by
  have ht : P.inclusion t ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨t,rfl⟩
  have hf := (cartan_compact_iff_complexTheta_fixed P _).mp ht
  change complexificationLieEquiv P.theta (P.inclusion t) = _ at hf
  rw [hθ] at hf
  rw [← ABPTV.InvariantDifferentials.inclusion_real P hr]
  have he := signature_normalized_conjugation (Fin ε) (Fin a) (Fin δ) (Fin b) (P.inclusion t)
  change _ = -(matrixTheta (orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b))
    (matrixLie (len) ((φ) (P.inclusion t)).val))ᴴ at he
  rw [← matrixLie_theta,← signaturePairedComplexificationEquiv_theta,hf] at he
  exact he

variable {B₀ V : Type} [CommRing B₀] [HopfAlgebra ℝ B₀]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B₀) V)
  (b₀ : Basis (OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)) ℂ V)
local notation "κ₂" => (CoordinateConjugation.complexification B₀).tangent

include hθ in
theorem signature_product_real (hr : P.AdjointDefinedOverReal)
    (h : ∀ x, tangentMatrix d b₀ ((κ₂) x) = -(tangentMatrix d b₀ x)ᴴ) :
    ∀ t u, tangentMatrix d (b₀.unitsSMul (len)) u = ((φ) (P.inclusion t)).val →
      tangentMatrix d (b₀.unitsSMul (len)) ((κ₂) u) = ((φ) (P.inclusion ((κ₁) t))).val := by
  intro t u he
  rw [tangentMatrix_rescale_iff] at he ⊢
  rw [h,he,signature_compact_conjugation P hθ hr]

end ClassicalFPP.SectionSix
