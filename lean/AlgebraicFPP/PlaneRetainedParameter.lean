import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRetainedSummand
import AlgebraicFPP.PlaneResidualData
import AlgebraicFPP.PlaneChosenEntries
import AlgebraicFPP.SignatureTailImages
import AlgebraicFPP.PlaneFamilySeries

/-! The retained lowest type together with its actual signed parameter in Lemma 7.3. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2540000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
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
local notation "l₀" => SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "j₀" => tailAxes (ε := 0) (δ := 1) hr ht
local notation "S₀" => Set.range (j₀)
local notation "θ₁" => signatureRealCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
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
local notation "Yt" => signatureChosenCompactDualBasis (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "Tt" => signatureChosenCompactCartanEquiv (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "Ct" => signatureStandardCompactCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "Ht" => signatureChosenPositiveElement (Fin 0) (Fin 1)
variable {v : FullIndex a b 0 1 → ℝ}
variable {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}


local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P hθ D Q C hD
local notation "c₁" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin (rank α β))
  (Fin 1) (Fin (zeroLength β))

/-- The same simple constituent realizes the retained lowest weight and
the signed entries of the fine representative in every compatible Cartan. -/
theorem retained_lowest_parameter
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hx : ∀ i, (ec) (.inl i) C.compactGrading = 0 ↔ a - rank α β ≤ i.val)
    (hy : ∀ i, (ec) (.inr i) C.compactGrading = 0 ↔ b - zeroLength β ≤ i.val)
    (j : Fin (rank α β)) (pr : Parameters R
      (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) x) :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A))
      (K₁ : ABPTV.CompactRealization A) (_ : PreconnectedSpace K₁.K)
      (P₁ : CartanPair A (l₀)) (R₁ : P₁.pairCoordinates.Presentation)
      (hP₁ : P₁.AdjointDefinedOverReal) (hθ₁ : P₁.theta = (θ₁))
      (D₁ : CompactWeightData P₁) (hD₁ : D₁.h = (Ct) P₁)
      (Y : HC.{0} R₁.pair) (τ : CompactType A) (p : D.h →ₗ[ℂ] D₁.h)
      (T₁ : SpinTorus D₁ (Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁))),
      let f := (s.tail hr ht).basis ((Yt) P₁ D₁ hθ₁ hD₁)
      HasSignatureAction P₁ ∧ D₁.HasKillingNorm ∧
      D₁.positiveElement = (Ht) P₁ D₁ hθ₁ hD₁ ∧
      (∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1) ∧
      Simple Y ∧ T₁.Genuine Y ∧ D₁.IsLowest (ABPTV.inCoordinates R₁ Y).coaction τ ∧
      D₁.IsHighestWeight τ (R.initial f) ∧ TailProjection (ec) f p hr ht ∧
      CoveredFactor D X μ (spinRows (ec) α β) h23 D₁ p (R.initial f)
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      ChosenSpinFactor P Q hr ht α β s (C.fineParameter I h23 - Q.rhoU)
        (P₁.pairCoordinatesConjugation hP₁) (ABPTV.inCoordinates R₁ Y) ∧
      HasTailCharacter P Q hr ht (C.fineParameter I h23 - Q.rhoU) (ABPTV.inCoordinates R₁ Y).action ∧
      ∀ {B₁ : Type} [CommRing B₁] [HopfAlgebra ℂ B₁] (Q₁ : ProperThetaStableParabolic P₁ B₁)
        (C₁ : BottomLayerCartan D₁ Q₁), ∃ η : Dual ℂ Q₁.C.h,
          HasInfinitesimalCharacter (ABPTV.inCoordinates R₁ Y).action (Q₁.C.centralCharacter η) ∧
          R.Realizes x (fun i ↦ (((s.tail hr ht).fullBasis
            ((c₁) P₁ hθ₁ D₁ Q₁ C₁ hD₁)).repr η (.inl i)).re) := by
  obtain ⟨P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,hp₁,hN₁,hpos₁,⟨T₁⟩,hY,ho,hτ,tail,fac,chosen,hχ⟩ :=
    retained_spin_summand P hθ D Q C hD hr ht s h23 I K hp T hpos hμ hw hx hy
  let hf := CompactFactor.finite_type (U₁)
  obtain ⟨K₁,hK₁⟩ := compact_component (U₁) K
  have h₁ := generated_connected (U₁)
  have hτ₀ := hτ
  rw [show tailWeight β ht = 0 from SectionFive.zero_tailWeight R.odd] at hτ₀
  obtain ⟨G₁,hgen⟩ := mixed_residual_data R P₁ hθ₁ D₁ hD₁ hpos₁ h₁ (s.tail hr ht)
    Y T₁ j hN₁ hP₁ hτ₀ hY ho
  have hmin := CoveredFactor.lowest_on_spin_rows (D := D) (D₁ := D₁)
    (α := α) (β := β) («hr» := hr) («ht» := ht) (E := Basis.ofEquivFun (coords))
    (F := Basis.ofEquivFun ((Tt) P₁ D₁ hθ₁ hD₁)) (s := s) fac K₁ T T₁
    (mixed_compact_coordinates P hθ D C hD hpos) G₁ tail ho hτ
  rw [show tailWeight β ht = 0 from SectionFive.zero_tailWeight R.odd] at fac
  refine ⟨coordinate (U₁),inferInstance,inferInstance,hf,K₁,hK₁,P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,T₁,hp₁,hN₁,hpos₁,h₁,hY,hgen,
    hmin,hτ₀,tail,fac,chosen,hχ,?_⟩
  intro B₁ _ _ Q₁ C₁
  exact ChosenSpinFactor.realizes P R P₁ hθ D hD hθ₁ D₁ hD₁ C Q₁ C₁ s _ chosen pr

#print axioms retained_lowest_parameter
end ClassicalFPP.SectionSix
