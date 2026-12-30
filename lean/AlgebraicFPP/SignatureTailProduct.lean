import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureTailEmbedding
import AlgebraicFPP.OrthogonalRealTensor
import AlgebraicFPP.SignatureTailAction
import AlgebraicFPP.SignatureKilling

/-! The real tensor decomposition on a retained orthogonal tail. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "θ₁" => signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "U" => block (φ) (S₀) (X₀)
local notation "U₁" => summandTangents Q (φ) (S₀)
local notation "A₁" => coordinate (U₁)
local notation "U₂" => summandTangents Q (φ) (S₀)ᶜ
local notation "A₂" => coordinate (U₂)
local notation "L₂" => block (φ) (S₀)ᶜ (X₀)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]
local notation "π₁" => CompactFactor.restrict (U₁)

private theorem signature_tail_product_of_embedding (K : ABPTV.CompactRealization A₀)
    (hp : HasSignatureAction P) (hz : ∀ i, (d₀) i = 0 ↔ i ∈ S₀)
    (Z : Representations.{0} Q.leviPair) (hi : Z.IsIrreducible) (hZ : Z.IsHarishChandra)
    (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
    (hT : ∀ x, (e (complexificationLieEquiv (θ₁) x)).val =
      complexificationLieEquiv P.theta (e x).val)
    (hR : ∀ x, (e (complexificationConjugation (l₀) x)).val =
      complexificationConjugation
        (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)) (e x).val)
    (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) :
    ∃ (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
      (P₁ : CartanPair (A₁) (l₀)) (R₁ : P₁.pairCoordinates.Presentation) (hP₁ : P₁.AdjointDefinedOverReal)
      (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) (_ : N.Presentation) (γ₂ : PairConjugation N)
      (_ : SectionFive.CompactRealization γ₂)
      (Y : HC.{0} R₁.pair) (W : Representations.{0} N)
      (T : LeviCover (Q.leviPairConjugation C.realAdjoint) (P₁.pairCoordinatesConjugation hP₁) γ₂ Z
        (ABPTV.inCoordinates R₁ Y) W),
      Simple Y ∧ W.IsIrreducible ∧ W.IsHarishChandra ∧ P₁.theta = (θ₁) ∧
      (∀ x y, (T.map.lie (x,y)).val = (e x).val + y.val) ∧
      (∀ X, (e (P₁.inclusion X)).val = P.inclusion (coordinateTangentMap (π₁) X)) ∧
      (∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) ∧
      Function.Injective N.inclusion ∧ HasSignatureAction P₁ := by
  let O : OrthogonalCut Q (φ) (S₀) := signatureKernelCut P hθ D Q C hD hz
  have hTensor := OrthogonalCut.tensor_on_real_factor (P := P) (Q := Q) («φ» := (φ))
    (s := (S₀)) (l := (l₀)) O K C.realAdjoint C.ambientConnected (θ₁) e
    (signature_cartan_involution (Fin ε) (Fin r) (Fin δ) (Fin t)) hT hR Z hi hZ
  obtain ⟨P₁,R₁,hP₁,N,R₂,γ₂,K₂,Y,W,T,hY,hW,hc,hθ₁,hL,hj,hN⟩ := hTensor
  have hsig : HasSignatureAction P₁ := by
    refine HasSignatureAction.on_tail P hr ht P₁ hp (compact K (U₁)).algebraicPoints
      (generated_connected (U₁)) (π₁) ?_ ?_
    · intro X
      let SupportedMatrix : (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)) → Prop :=
        fun x ↦ Supported (S₀) ((φ) x).val
      exact Eq.mp (congrArg SupportedMatrix (hj X)) (e (P₁.inclusion X)).property.1
    intro X
    let submatrixAt : (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)) → _ :=
      fun x ↦ ((φ) x).val.submatrix (j₀) (j₀)
    exact (congrArg submatrixAt (hj X)).symm.trans (hM (P₁.inclusion X))
  exact ⟨e,P₁,R₁,hP₁,N,R₂,γ₂,K₂,Y,W,T,hY,hW,hc,hθ₁,hL,hj,hM,hN,hsig⟩

/-- The selected inducing module on a cover of its real Levi is the
tensor product of a module for the retained signature and one for the
complementary group. The defining action on the first group is the
restriction of the original one to the prescribed rows. -/
theorem signature_tail_product (K : ABPTV.CompactRealization A₀)
    (hp : HasSignatureAction P) (hz : ∀ i, (d₀) i = 0 ↔ i ∈ S₀)
    (Z : Representations.{0} Q.leviPair) (hi : Z.IsIrreducible) (hZ : Z.IsHarishChandra) :
    ∃ (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
      (P₁ : CartanPair (A₁) (l₀)) (R₁ : P₁.pairCoordinates.Presentation) (hP₁ : P₁.AdjointDefinedOverReal)
      (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) (_ : N.Presentation) (γ₂ : PairConjugation N)
      (_ : SectionFive.CompactRealization γ₂)
      (Y : HC.{0} R₁.pair) (W : Representations.{0} N)
      (T : LeviCover (Q.leviPairConjugation C.realAdjoint) (P₁.pairCoordinatesConjugation hP₁) γ₂ Z
        (ABPTV.inCoordinates R₁ Y) W),
      Simple Y ∧ W.IsIrreducible ∧ W.IsHarishChandra ∧ P₁.theta = (θ₁) ∧
      (∀ x y, (T.map.lie (x,y)).val = (e x).val + y.val) ∧
      (∀ X, (e (P₁.inclusion X)).val = P.inclusion (coordinateTangentMap (π₁) X)) ∧
      (∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) ∧
      Function.Injective N.inclusion ∧ HasSignatureAction P₁ := by
  let tail := signature_tail_embedding P hθ D Q C hD hr ht hz
  let hs := tail.choose_spec
  exact signature_tail_product_of_embedding P hθ D Q C hD hr ht K hp hz Z hi hZ
    tail.choose hs.1 hs.2.1 hs.2.2

end ClassicalFPP.SectionSix
