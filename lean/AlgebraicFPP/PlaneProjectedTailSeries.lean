import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureFromProjection
import AlgebraicFPP.PlaneProjectedSummand
import AlgebraicFPP.PlaneOrthogonalSummand
import AlgebraicFPP.PlaneSignatureFamily
import AlgebraicFPP.SignatureTailImages
import AlgebraicFPP.PlaneFamilySeries

/-! Induction on the proper residual spin factor of Lemma 7.3. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 485000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD


local notation "φ" => signaturePairedComplexificationEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)

local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD

open SectionSeven
variable {α : Weight a} {β : Weight b} (R : Cut α β)
local notation "hr" => R.size
local notation "ht" => SectionFive.zeroLength_le β
local notation "j₀" => tailAxes (ε := 0) (δ := 1) hr ht
local notation "S₀" => Set.range (j₀)
local notation "U₁" => summandTangents Q (φ) (S₀)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [Nonempty (OrthogonalCompactIndex (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
variable (s : PlaneSigns a b 0 1)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
local notation "ec" => s.basis (basis₀)
local notation "Z" => C.selectedAtFineParameter I h23
variable {v : FullIndex a b 0 1 → ℝ}
variable {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}

local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P hθ D Q C hD

theorem projected_plane_series
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - rank α β ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - zeroLength β ≤ i.val)
    (hparameterReal : (Z).parameter ∈ Q.C.rootSystem.rootSpan ℝ)
    (ha : I.lambdaA = realCoordinateWeightMap (ec)
      (fun i ↦ SectionSeven.contents α β 0 1 (.inl i)))
    (pr : Parameters R (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) x)
    (gap : Exceptional (SectionSeven.contents α β 0 1)
      (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) h)
    (hj : Selected R x h j)
    (laws : PlaneInductionTheorems) :
    PlaneSeries (ec) X μ h23 R x h j := by
  obtain ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,⟨T₁⟩,hY,ho,hτ,tail,fac,chosen,hχ⟩ :=
    orthogonal_spin_summand P hθ D Q C hD hr ht s h23 I K hp T hpos hμ hw hx hy
  obtain ⟨V,hm,hpair⟩ := IsOrthogonalFactor.projection P hθ D Q C hD hr ht s h23 I
    _ ha hparameterReal chosen
  rw [show tailWeight β ht = 0 from SectionFive.zero_tailWeight R.odd] at hτ fac
  letI := CompactFactor.finite_type (U₁)
  obtain ⟨K₁,hK₁⟩ := compact_component (U₁) K
  have h₁ := generated_connected (U₁)
  letI : MeasurableSpace K₁.K := borel _
  letI : BorelSpace K₁.K := ⟨rfl⟩
  let w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ :=
    fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) (.inl (tailSlots hr ht i))).re
  have ew : R.Realizes x w := pr.realizes (fun _ ↦ rfl)
  obtain ⟨τ',hτ',S,J,F,hJ⟩ :=
    signature_from_projection R P₁ hθ₁ D₁ hD₁ hpos₁ h₁ hp₁ K₁ (s.tail hr ht) Y laws T₁ hN₁
      pr gap hj hP₁ hτ hY ho (HasTailCharacter.real P Q hr ht hχ hparameterReal) V hm w hpair ew
  exact PlaneFamily.retained_series F hJ tail hτ hτ' hP₁ fac

#print axioms projected_plane_series
end ClassicalFPP.SectionSix
