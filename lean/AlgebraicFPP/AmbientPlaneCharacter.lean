import AlgebraicFPP.IdealCoefficient
import AlgebraicFPP.PlaneLevi
import AlgebraicFPP.SignatureIdeal

/-! The same argument for the original group when the content is zero. -/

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

open Langlands.HarishChandra UniversalEnvelopingAlgebra

variable {A₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan E I F K)
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  (A : Frame (OrthogonalCompactIndex E I F K) J M)
  (hD : A.form = realOrthogonalSignatureMatrix E I F K ∨
    A.form = -realOrthogonalSignatureMatrix E I F K)
  (hdim : Fintype.card M < Fintype.card J)
  (i : J) (p : I ⊕ K) (hi : A.reflection i = axisFlip ((firstAxis E I F K) p))

local notation "d" => signatureMatrices E I F K
local notation "f₁" => planeFlip E I F K
local notation "U" => UniversalEnvelopingAlgebra ℂ

include hθ hD hdim hi C in
theorem ambient_plane_character (hT : A.grading = 0)
    (Y : Representations.{0} P.pairCoordinates)
    (τ : CompactType A₀) (ho : τ.Occurs Y.coaction) (ζ : Module.Dual ℂ D.h)
    (hζ : D.IsHighestWeight τ ζ)
    (hz : ∀ H : D.h, A.Supported ((d) H.val.val) → ζ H = 0)
    (χ : Subalgebra.center ℂ (U (𝔤)) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter Y.action χ) :
    χ.comp (envelopingCenterMapOfLieEquiv ((f₁) p)) = χ := by
  have hL := A.ambient hD hT
  let J₀ := ambientAngles E I F K A hθ hD hT
  have hJ (H : D.h) (hh : H.val ∈ J₀) : ζ H = 0 := hz H hh
  obtain ⟨v,r,hr,hr'⟩ := C.ambient_ideal_coefficient Y τ ho ζ hζ J₀ hJ
  have ha (W : Matrix J J ℝ) (hw : Wᵀ = -W) :
      let Z := (1 : ℂ) ⊗ₜ[ℝ] A.angle hL W hw
      Y.action Z v = 0 ∧ ∀ w, r (Y.action Z w) = 0 := by
    let X := A.angle hL W hw
    have hx := angle_compact E I F K hθ A W hw X rfl
    exact hr' ⟨_,hx.1⟩ hx.2
  exact A.complexified_character_fixed hL (LieEquiv.refl : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤)) Y.action hχ v r hr
    (fun W hw ↦ (ha W hw).1) (fun W hw ↦ (ha W hw).2) hdim i _
    (planeFlip_ambient_acts E I F K A i p hi)

end ClassicalFPP.OrthogonalReflection
