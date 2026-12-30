import AlgebraicFPP.Symplectic.QuaternionicRetainedMember
import AlgebraicFPP.Symplectic.QuaternionicWholeFactor
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalQuaternionicParameters
import ClassicalFPP.SectionFiveTailAxes

/-! The retained factor and its two changes of compact weight. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "ho" => o.bounds hα hβ
local notation "a" => zeroLength γ
local notation "s" => retainedRank η (a)
local notation "m" => (a) - (s)
local notation "ht" => (retainedRank_bounds (ho).2.1 (ho).2.2).2.2
local notation "lam" => tailWeight η (ht)
local notation "c" => quaternionicContentCoordinates α β


/-- A spectral crossing moves the indicated subset of the already
identified residual induction. -/
theorem retained_moving_parameters {f : CartanData} (x : Fin (s) → ℝ)
    (lines : ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) x)
    (hJ : HasRetainedFactor α β hα hβ X μ h23 o x)
    {v : Fin p ⊕ Fin q → ℝ} (spec : f.Spectrum (c) v) {ℓ h : ℝ}
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (bound : f.Boundary ℓ h) (hit : f.SmallCrossing h) :
    ∃ F : QuaternionicDeformationParameters (s) (m) (lam),
      HasRetainedFactor α β hα hβ X μ h23 o (F.exponentsAt 0) := by
  obtain ⟨F,hF,_⟩ := CartanData.moving_lines
    (fun _ ↦ small_mem_retainedSet (ho).1 (ho).2.1 (ho).2.2) lines
    (retained_weight_bound (ho).2.1 (ho).2.2).2 spec gap bound hit
  refine ⟨F,?_⟩
  rw [hF]
  exact hJ

include hX hlow hμ in
/-- The original rows determine the line degrees and the unmatched
compact string. The inducing constituent is selected before either
of the two changes in Proposition 5.3 is specified. -/
theorem retained_parameters
    (hord : OrdinaryCorrespondenceStatement)
    {f : CartanData} (hf : HasFineRows α β hα hβ X f) (rows : f.Rows (c))
    {v : Fin p ⊕ Fin q → ℝ} (spec : f.Spectrum (c) v) {ℓ h : ℝ}
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (bound : f.Boundary ℓ h) (hit : f.SmallCrossing h) :
    ∃ F : QuaternionicDeformationParameters (s) (m) (lam),
      HasRetainedFactor α β hα hβ X μ h23 o (F.exponentsAt 0) := by
  obtain ⟨x,lines,_,hJ⟩ := retained_member α β hα hβ X μ hX hlow hμ h23 o hord hf rows
  exact retained_moving_parameters α β hα hβ X μ h23 o x lines hJ spec gap bound hit

end ClassicalFPP.SectionFive
