import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureZeroImages
import AlgebraicFPP.PrincipalRetainedCharacter
import AlgebraicFPP.SpinMotionRank
import AlgebraicFPP.SelectedRealParameter

/-! The principal images at the actual infinitesimal character of the selected Levi. -/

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

local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
open SectionSeven
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
open CategoryTheory
variable {α : Weight a} {β : Weight b} (s : PlaneSigns a b ε δ)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
local notation "ec" => s.basis (basis₀)
local notation "x₀" => (fun i ↦ SectionSeven.contents α β ε δ (.inl i))
local notation "Z" => I.selectedLevi h23
variable {v : FullIndex a b ε δ → ℝ}
local notation "L₀" => SectionSeven.lines ((ε + δ) % 2) (SectionSeven.contents α β ε δ) v
local notation "r₀" => zeroRank α β ε δ
local notation "t₀" => zeroRank β α δ ε
local notation "hr₀" => zeroRank_bound α β ε δ
local notation "ht₀" => zeroRank_bound β α δ ε
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀))
local notation "J₀" => OrthogonalCompactIndex (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀))

local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

theorem principal_spin_zero
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hz : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hg : C.compactGrading = C.projectedParameterCompactGrading
      (realCoordinateWeightMap (ec) (x₀)))
    {T : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))}
    (Λ : T.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hv : ∀ i, v i = ((s.fullBasis (c₀)).repr ((Z).parameter + Q.rhoU) i).re)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    SpinZeroImages P Q s (α := α) (β := β) (Z).parameter v := by
  intro _ _ _ _ hnz
  have hreal := (Z).parameter_real ((ABPTV.inCoordinates_simple ρP X).mpr I.irreducible) Λ hχ
  have hs := signature_spin_support P hθ D Q C hD (hr₀) (ht₀) s ha hb he hd rfl rfl hz hnz hg
  have hk := signature_spin_kernel P hθ D Q C hD (hr₀) (ht₀) s ha hb he hd rfl rfl hs
  obtain ⟨e,P₁,R₁,hP₁,N,R₂,γ₂,k₂,Y,W,M,hY,hW,_,hθ₁,hL,hj,hM,hi,hp₁⟩ :=
    signature_tail_product P hθ D Q C hD (hr₀) (ht₀) K hp hk (Z).inducing
      (Z).irreducible (Z).harishChandra
  intro A _ _ _ T₁ R₁' hθ'
  exact principal_retained_character (A₀ := A₀) (α := α) (β := β) (ξ := (Z).parameter)
    (v := v) (a := a) (b := b) (r := (r₀)) (t := (t₀)) (ε := ε) (δ := δ) P hθ D Q C hD (hr₀) (ht₀) e M.map.lie hL hM
    s ha hb he hd rfl rfl hnz hreal hv laws ints T₁ hθ'

#print axioms principal_spin_zero
end ClassicalFPP.SectionSix
