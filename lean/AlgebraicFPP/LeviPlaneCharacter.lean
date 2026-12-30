import AlgebraicFPP.IdealCoefficient
import AlgebraicFPP.PlaneLevi
import AlgebraicFPP.SignatureIdeal

/-! The Levi central character is invariant under a single reversal. -/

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

variable (a : I → ℝ) (b : K → ℝ)
  (hg : Q.grading.val = Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
  (hT : A.grading = signatureRotationMatrix E I F K a b)

local notation "e" => signatureOriginalLeviComplexificationEquiv E I F K Q a b hg
local notation "ι" => signatureCentralizerRealInclusion E I F K a b
local notation "L" => Q.l.comap P.k.incl

include hθ hD hdim hi hg hT in
theorem levi_plane_character (Y : Representations.{0} Q.leviPair)
    (τ : LeviCompactType B) (ho : τ.Occurs Y.coaction) (ζ : C.Weight)
    (hζ : C.IsLeviHighestWeight τ ζ)
    (hz : ∀ H : D.h, A.Supported ((d) H.val.val) → ζ H = 0)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter Y.action χ)
    (hf : (f₁) p Q.grading.val = Q.grading.val) :
    χ.comp (envelopingCenterMapOfLieEquiv (Q.onLevi ((f₁) p) hf)) = χ := by
  have hL := A.centralizer hD hT
  let J₀ := leviAngles E I F K A Q a b hθ hD hg hT
  have hJ (H : D.h) (hh : C.compactCartanIntoLevi H ∈ J₀) : ζ H = 0 := hz H hh
  obtain ⟨v,r,hr,hr'⟩ := C.levi_ideal_coefficient Y τ ho ζ hζ J₀ hJ
  have ha (W : Matrix J J ℝ) (hw : Wᵀ = -W) :
      let Z := (e) ((1 : ℂ) ⊗ₜ[ℝ] A.angle hL W hw)
      Y.action Z v = 0 ∧ ∀ w, r (Y.action Z w) = 0 := by
    let X := A.angle hL W hw
    let Z := (e) ((1 : ℂ) ⊗ₜ[ℝ] X)
    have hx := angle_compact E I F K hθ A W hw ((ι) X) rfl
    have he : Z.val = (1 : ℂ) ⊗ₜ[ℝ] ((ι) X) := levi_tmul_ambient E I F K Q a b hg 1 X
    have hk : Z.val ∈ P.k := he.symm ▸ hx.1
    let X₀ : L := ⟨⟨Z.val,hk⟩,Z.property⟩
    apply hr' Z X₀ rfl
    change A.Supported ((d) Z.val)
    rw [he]
    exact hx.2
  exact A.complexified_character_fixed hL (e) Y.action hχ v r hr
    (fun W hw ↦ (ha W hw).1) (fun W hw ↦ (ha W hw).2) hdim i _
    (planeFlip_acts E I F K Q a b hg A i p hi hf)

end ClassicalFPP.OrthogonalReflection
