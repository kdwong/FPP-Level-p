import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalRetainedProjection
import AlgebraicFPP.PrincipalTailSpectrum
import AlgebraicFPP.SignatureTailImages
import AlgebraicFPP.SignatureFactorBorel
import AlgebraicFPP.SignatureRetainedSeries
import AlgebraicFPP.GeneratedCompactComponent

/-! Restriction of the infinitesimal character and the ordered spin series on the retained factor. -/

noncomputable section
set_option Elab.async false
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

local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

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
local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
open SectionSeven.Axes

theorem principal_retained_character
    (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
    (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
    (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
    (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
    (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hnz : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)))
    {ξ : Dual ℂ Q.C.h} (hreal : ξ ∈ Q.C.rootSystem.rootSpan ℝ)
    {v : FullIndex a b ε δ → ℝ} (hv : ∀ i, v i = ((s.fullBasis (c₀)).repr (ξ + Q.rhoU) i).re)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    TailSpinImages P Q hr ht s α β ξ v := by
  unfold TailSpinImages
  intro L₀ A _ _ _ P₁ R₁ hθ₁ D₁ hD₁ K₁ _ hP₁ Y τ hp₁ hN₁ hpos₁ R h₁ hY ho hτ hχ J hJ
  obtain ⟨B₁,_,_,Q₁,_,⟨C₁⟩⟩ :=
    signature_factor_borel P₁ hθ₁ D₁ hD₁ he hd hnz hN₁ hP₁ h₁
  obtain ⟨j,hj⟩ := zero_order_tail hr ht ha hb he hd hm hn
  have hspec := principal_tail_spectrum P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C Q₁ C₁ e L hL hM hχ
    hreal s L₀.x j (fun i ↦ congrArg abs ((hv _).symm.trans (congrArg v (hj i))))
  exact principal_retained_projection P₁ hθ₁ D₁ hD₁ (s.tail hr ht) K₁ hP₁ hp₁ hN₁ h₁ R
    hpos₁ he hd ha hb hm hn rfl rfl hnz hY ho hτ hspec hJ laws ints

#print axioms principal_retained_character
end ClassicalFPP.SectionSix
