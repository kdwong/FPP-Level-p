import AlgebraicFPP.SignatureRetainedMotion
import AlgebraicFPP.SignatureSpinSymmetry
import AlgebraicFPP.OrientedChamber

/-! Ordinary deformations of the orthogonal factor in Proposition 7.2. -/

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
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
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

open SectionSeven.Axes
open LieModule
variable (s : PlaneSigns a b ε δ) {m n : ℕ} {α : Weight m} {β : Weight n}
local notation "e₀" => s.basis (basis₀)
variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]
open CategoryTheory
local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
variable {μ : CompactType A₀} {X : HC.{0} ρP.pair}

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {v : FullIndex m n ε δ → ℝ}

local notation "L₀" => SectionSeven.lines ((ε + δ) % 2) (SectionSeven.contents α β ε δ) v

variable {A₁ g : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₁ : CartanPair A₁ g} [ρP₁ : P₁.pairCoordinates.Presentation] {D₁ : CompactWeightData P₁}
  {Y : HC.{0} ρP₁.pair} {U : CompactType A₁}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₁.h)} {h23 : ABPTV.Theorem23Statement P₁}

/-- A projected lowest type and the ordinary images on the retained
factor suffice for the zero block. The sign of the last coordinate is
taken in the dominant chamber of the original group. -/
theorem signature_retained_series
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (he : ε ≤ 1) (hd : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (ha : Antitone α) (hb : Antitone β)
    (hX : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hχ : ∃ T : PositiveCartan (ℂ ⊗[ℝ] g₀),
      T.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρP X).action)
    (hm : a = zeroRank α β ε δ) (hn : b = zeroRank β α δ ε)
    {hma : a ≤ m} {hnb : b ≤ n} (p : D₁.h →ₗ[ℂ] D.h) (tail : TailProjection e (e₀) p hma hnb)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) 0 0))
    (factor : CoveredFactor D₁ Y U (spinRows e α β) h23 D p (spinRows (e₀) 0 0)
      (P.pairCoordinatesConjugation C.realAdjoint) (ABPTV.inCoordinates ρP X))
    (source : ∀ I, LineMotion (L₀).d (L₀).x I →
      RetainedSpinImages P hθ D hD s K C.realAdjoint X μ (L₀).x I (L₀).d α β) :
    OrientedZeroSeries e Y U h23 α β ε δ v := by
  have hs := signature_spin_symmetry (α := (0 : Weight a)) (β := (0 : Weight b))
    P hθ D hD R C.ambientPoints C.ambientConnected (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl) he hd (Q := ε = 1 ∧ δ = 1) (fun h k ↦ ⟨h,k⟩)
  rw [retained_zero_count ha hb he hd hm hn] at hs
  intro I hI
  have hd' : (L₀).d ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  obtain ⟨_,tensor,L⟩ := signature_retained_motion P hθ D hD s K C.realAdjoint
    hp hN C.ambientPoints C.ambientConnected he hd hpos hμ hm hn hd' hX ho hχ hI (source I hI)
  exact .ordinary P X μ C hm hn (e₀) (oriented_shifted_chamber P hθ D hD C s hpos)
    p tail hμ factor hs tensor L

end ClassicalFPP.SectionSix
