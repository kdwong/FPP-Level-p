import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureTailImages
import AlgebraicFPP.SpinMotionRank
import AlgebraicFPP.SelectedRealParameter

/-! The zero-block reduction, including the low ranks without a moving line. -/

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

/-- The ordinary images are required only at the actual ranks of the
zero block and only in dimensions admitting a moving line. -/
def SpinZeroImages (ξ₀ : Dual ℂ Q.C.h) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ [FiniteDimensional ℝ (l₀)] [IsKilling ℝ (l₀)] [IsKilling ℂ (ℂ ⊗[ℝ] l₀)]
    [Nonempty (J₀)], 2 < Fintype.card (J₀) →
    TailSpinImages P Q (hr₀) (ht₀) s α β ξ₀ v

theorem signature_zero_of_images
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (R : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hz : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hg : C.compactGrading = C.projectedParameterCompactGrading
      (realCoordinateWeightMap (ec) (x₀)))
    {T : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))}
    (Λ : T.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (source : SpinZeroImages P Q s (α := α) (β := β) (Z).parameter v) :
    OrientedZeroSeries (ec) X μ h23 α β ε δ v := by
  intro J hJ
  have hnz : 2 < Fintype.card (J₀) :=
    retained_moving_card ha hb he hd rfl rfl rfl rfl hJ
  letI : Nonempty (J₀) := Fintype.card_pos_iff.mp (by omega)
  letI : FiniteDimensional ℝ (l₀) :=
    Module.Finite.of_injective (l₀).incl.toLinearMap (fun _ _ h ↦ Subtype.ext h)
  letI : IsKilling ℝ (l₀) :=
    signature_killing_of_card (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀)) hnz
  letI : IsKilling ℂ (ℂ ⊗[ℝ] l₀) := isKilling_complexification
  have hparameterReal := (Z).parameter_real ((ABPTV.inCoordinates_simple ρP X).mpr I.irreducible) Λ hχ
  exact signature_retained_of_tail P hθ D Q C hD (hr₀) (ht₀) s h23 I K hp R hpos
    ha hb he hd rfl rfl hμ hw hz hnz hg hparameterReal (source hnz) J hJ

end ClassicalFPP.SectionSix
