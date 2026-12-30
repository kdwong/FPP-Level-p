import AlgebraicFPP.CompactBorelProjection
import AlgebraicFPP.CompactBorelCharacter
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.SelectedStage
import AlgebraicFPP.ReductiveLevis
import AlgebraicFPP.GeneralLowest
import AlgebraicFPP.Main

/-! An irreducible object of a compact pair is properly induced in the
good range when the root system is nonempty. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

variable (hall : P.k = ⊤)

local notation "C" => D.fullOfCompact hall
variable (hD : D.HasKillingNorm)

variable (hr : Nonempty (D.fullOfCompact hall).h.root)
local notation "H" => D.borelElement hall hD

variable (T : BottomLayerCartan (B := compactGradingStabilizer P (D.borelElement hall hD).val)
  D (D.compactBorel hall hD hr))
variable {τ : CompactType A} {μ : Module.Dual ℂ D.h}

open CategoryTheory Langlands.HarishChandra ABPTV RationalComodule

local notation "Q₀" => D.compactBorel hall hD hr

theorem compactBorel_good (hμ : D.IsHighestWeight τ μ) (ξ : Module.Dual ℂ (Q₀).C.h)
    (he : ξ.comp T.includeCompact = μ) (a : (Q₀).RadicalRoot) :
    0 < (Q₀).shiftedPairing ξ a := by
  have hreg : ∀ b : (C).h.root, (b.val (Q₀).grading).re ≠ 0 := D.borelElement_regular hall hD
  have hp : (C).rootBase.IsPos a.val := ((Q₀).positive_iff_of_regular hreg _).mp a.property
  have hh := (D.regular_shift_coroot hall hD hμ 1 (by decide) a.val hp).2
  have hv : (ξ + (Q₀).rhoU).comp T.includeCompact = μ + D.rho := by
    rw [LinearMap.add_comp,he,(Q₀).rhoU_of_regular hreg,D.compactBorel_inclusion hall hD hr T]
    exact congrArg (μ + ·) (D.full_halfSum_compact hall)
  rw [one_smul,← hv,LinearMap.comp_apply,D.compactBorel_inclusion hall hD hr T] at hh
  change 0 < ((ξ + (Q₀).rhoU)
    (D.compactLift hall (D.coroot (D.compactRoots hall a.val)))).re at hh
  rwa [D.compactRoots_coroot] at hh

section
variable [R : P.pairCoordinates.Presentation]
  [U : (D.compactBorel hall hD hr).ambientPair.Presentation] {X : HC.{0} R.pair}

theorem compactBorel_good_of_correspondence (hμ : D.IsHighestWeight τ μ)
    (Z : ABPTV.CorrespondingLeviDatum T X μ (μ + D.rho)) :
    ∀ a, 0 < (Q₀).shiftedPairing Z.parameter a := by
  have hreg : ∀ b : (C).h.root, (b.val (Q₀).grading).re ≠ 0 := D.borelElement_regular hall hD
  apply D.compactBorel_good hall hD hr T hμ
  have he := Z.weight_shift
  rw [T.shift_eq_zero_of_compact hall,add_zero] at he
  exact (T.regular_parameter hreg Z.inducing Z.parameter Z.character
    Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.lowest.1).trans he.symm

end

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))

include hr hD in
theorem compactBorel_realization (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal)
    (hk : ∀ e : ℂ ⊗[ℝ] A, e * e = e → e = 0 ∨ e = 1)
    (hi : GoodRangeSimple (P := P) ha)
    (h23 : letI := ambientPresentation P ha
           Theorem23Statement P)
    (X : HC.{0} (ambient P ha)) (hs : Simple X) :
    HasProperWeaklyGood ha X := by
  letI := ambientPresentation P ha
  let Y := inCoordinates (P := P.pairCoordinates) (ambientPresentation P ha) X
  letI : Nontrivial Y.V := ((simple_iff_irreducible (ambientPresentation P ha) X).mp hs).1
  obtain ⟨δ,hδ⟩ := D.exists_lowest Y.coaction
  obtain ⟨w,hw,_⟩ := hδ.2
  let Q := D.compactBorel hall hD hr
  let hb := K.reductiveLevis hP Q
  letI := restrictedPresentation Q hb
  let U := (D.compactBorelChambers hall hD hr).bottom hD hk hP
  let I := D.compactBorelInput hall hD hr U hs hδ hw
  let Z := I.selectedLevi h23
  obtain ⟨S,he⟩ := exists_selectedStage ha Q hb Z.toSelectedCohomologicalDatum
  apply SubquotientAt.realization ha X Q hb hs hi S
  rw [he]
  exact D.compactBorel_good_of_correspondence hall hD hr U hw Z

end CompactWeightData
end ClassicalFPP
