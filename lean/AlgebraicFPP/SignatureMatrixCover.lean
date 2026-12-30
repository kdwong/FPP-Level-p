import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureGraphReal
import AlgebraicFPP.SignatureDefiningAction
import AlgebraicFPP.OrthogonalMatrixSpinCover
import AlgebraicFPP.CompactColumnData

/-! Passage to a compact covering with the defining representation and
the spin periods in the two signature rows. -/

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

open ABPTV

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (L : CompactColumnData (OrthogonalCompactIndex
  (Fin ε) (Fin a) (Fin δ) (Fin b)))

private theorem signature_torus_on_columns :
    ∃ f : (ℂ ⊗[ℝ] L.B) →ₐc[ℂ] DiagonalLaurentCoordinate (Ix),
      (∀ j k : Ix, (halfTurn j).comp f.toAlgHom = (halfTurn k).comp f.toAlgHom) ∧
      ∀ j : Ix, tangentMatrix L.d (L.b.unitsSMul (len))
          (coordinateTangentMap f (diagonalLaurentTangent j)) =
        ((φ) ((2 : ℂ) • ((e₀) j).val.val)).val := by
  obtain ⟨f,hf,ht⟩ := L.torus (I := Ix) (signatureColumn ε δ)
  refine ⟨f,hf,fun j ↦ ?_⟩
  rw [tangentMatrix_rescale_iff,ht,signature_axis_rescale P hθ D hD]
  ext i k
  by_cases h : i = k <;> simp [Matrix.diagonal_apply,h]

include L in
/-- No hypothesis of descent of the defining orthogonal representation
to the original linear form is needed. -/
theorem signature_matrix_cover (K : CompactRealization A₀)
    (hr : P.AdjointDefinedOverReal) (hc : ∀ x : A, x*x = x → x = 0 ∨ x = 1)
    (R : SpinTorus D (e₀)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A') (p : Inflation A₀ A'),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      Nonempty (SpinTorus (p.weights D) (e₀)) ∧ HasSignatureAction (p.upstairs P) := by
  obtain ⟨f,hf,ht⟩ := signature_torus_on_columns P hθ D hD L
  obtain ⟨A',h₁,h₂,h₃,K',p,d',hk,hR,hact⟩ :=
    orthogonal_spin_cover P (M₀) (φ) L.d (L.b.unitsSMul (len)) R K L.K hc
      (tangentMatrix_bijective_unitsSMul L.d L.b (len) L.bijective)
      (signature_product_real P hθ L.d L.b hr L.real) f hf ht
  exact ⟨A',h₁,h₂,h₃,K',p,hk,hR,L.V,L.add,inferInstance,d',L.b.unitsSMul (len),hact⟩

end ClassicalFPP.SectionSix
