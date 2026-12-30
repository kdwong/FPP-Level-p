import AlgebraicFPP.AmbientPlaneCharacter
import AlgebraicFPP.PlaneZero
import AlgebraicFPP.SupportedCartan
import AlgebraicFPP.LargerZeroRow
import AlgebraicFPP.NormalizerCharacter

/-! A vanishing coordinate for the original group at zero grading. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K
local notation "u" => firstAxis E I F K

open Langlands.HarishChandra

variable [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "q" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "b₀" => Basis.ofEquivFun (q)
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "e₁" => signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD
local notation "f₁" => planeFlip E I F K
local notation "d" => signatureMatrices E I F K

variable [IsEmpty E] [IsEmpty F]

theorem ambient_even_zero
    (σ : ℝ) (hl : Larger σ (fun _ : I ↦ 0) (fun _ : K ↦ 0))
    (Y : Representations.{0} P.pairCoordinates)
    (τ : CompactType A₀) (ho : τ.Occurs Y.coaction) (ζ : Dual ℂ D.h)
    (hζ : D.IsHighestWeight τ ζ)
    (hz : ∀ p, σ * planeSign p = 1 → (e₀).repr ζ p = 0)
    (x : Dual ℂ Q.C.h) (hχ : HasInfinitesimalCharacter Y.action (Q.C.centralCharacter x)) :
    ∃ i, (e₁).repr x i = 0 := by
  obtain ⟨J,M,_,_,_,_,A,i,p,hform,hT,hd,hi⟩ :=
    zero_frame E I F K σ (fun _ ↦ 0) (fun _ ↦ 0) hl
  have hD' := Larger.form E I F K σ _ _ hl A hform
  have ht : A.grading = 0 := by
    rw [hT]
    ext n m
    rcases n with (n|n|n)|(n|n|n) <;> rcases m with (m|m|m)|(m|m|m) <;>
      simp [signatureRotationMatrix,compactRowRotation,compactPairRotation,Matrix.fromBlocks,
        Matrix.diagonal_apply]
  have hw : ∀ H : D.h, A.Supported ((d) H.val.val) → ζ H = 0 := by
    apply weight_zero E I F K P hθ D hD A σ _ _ hform hT ζ
    intro j hj _
    simpa only [signatureChosenCompactDualBasis,Basis.dualBasis_repr] using hz j hj
  have he := ambient_plane_character E I F K hθ C A hD' hd i p hi ht Y τ ho ζ hζ hw _ hχ
  have hh := planeFlip_normalizes E I F K P hθ D Q C hD p
  apply planeFlip_zero E I F K P hθ D Q C hD p hh x
  exact (Q.C.normalizer_character ((f₁) p) hh x).symm.trans he

end ClassicalFPP.OrthogonalReflection
