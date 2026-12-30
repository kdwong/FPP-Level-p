import AlgebraicFPP.CompactBorel
import AlgebraicFPP.CompactRegularWeight
import AlgebraicFPP.HCBottomLayerInput

/-! For the compact Borel there is no correction by projection.
The parameter associated to a highest weight μ is μ + ρ. -/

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

theorem compactBorel_inclusion :
    T.includeCompact = (D.compactLift hall).toLinearEquiv.toLinearMap := by
  ext x : 1
  exact Subtype.ext (T.include_eq x)

theorem compactBorel_root (a : (C).h.root) :
    T.root a = (D.compactRoots hall a).val.toLinear := by
  unfold BottomLayerCartan.root
  rw [D.compactBorel_inclusion hall hD hr T]
  rfl

theorem compactBorel_rho : T.rho (fun _ ↦ True) = D.rho := by
  unfold BottomLayerCartan.rho
  simp only [true_and,BottomLayerCartan.root,D.compactBorel_inclusion hall hD hr T]
  rw [← D.full_halfSum_compact hall]
  ext y : 1
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem compactBorel_dominant (hμ : D.IsHighestWeight τ μ) (m : ℕ) (hm : 0 < m) :
    T.Dominant (fun _ ↦ True) (μ + m • D.rho) := by
  refine ⟨D.regular_shift_real hall hD hμ m hm,?_⟩
  intro a _ ha
  rw [D.compactBorel_root hall hD hr T]
  exact (D.regular_shift_pairing hall hD hμ m hm a ha).le

theorem compactBorel_projection (hμ : D.IsHighestWeight τ μ) :
    T.IsLambdaA μ (μ + D.rho) := by
  refine ⟨D.compactBorel_dominant hall hD hr T hμ 2 (by decide),?_,?_⟩
  · simpa only [one_smul] using D.compactBorel_dominant hall hD hr T hμ 1 (by decide)
  intro η _
  rw [D.compactBorel_rho hall hD hr T,two_smul]
  rw [show μ + (D.rho + D.rho) - D.rho = μ + D.rho by abel,sub_self,map_zero]
  by_cases he : μ + D.rho - η = 0
  · simp [he]
  exact (D.positive _ he).le

theorem compactBorel_contains (hμ : D.IsHighestWeight τ μ) :
    T.ContainsLambdaAParabolic (μ + D.rho) := by
  intro a ha
  change (C).h.root at a
  change 0 ≤ (a.val (D.borelElement hall hD)).re
  by_contra! he
  let R := (C).rootSystem
  let _ := R.indexNeg
  have hn : R.root (-a) = -R.root a := R.root_eq_neg_iff.mpr rfl
  have hp : (C).rootBase.IsPos (-a) := by
    rw [(C).rootBase_isPos_iff]
    change 0 < (R.root (-a) (C).positiveElement).re
    rw [hn,LinearMap.neg_apply,Complex.neg_re]
    rw [D.borelElement_re] at he
    change 0 < -(a.val (C).positiveElement).re
    linarith
  have hh : 0 < D.weightForm (μ + D.rho) (T.root (-a)) := by
    rw [D.compactBorel_root hall hD hr T]
    simpa only [one_smul] using D.regular_shift_pairing hall hD hμ 1 (by decide) (-a) hp
  have hi : T.root (-a) = -T.root a := by
    change (R.root (-a)).comp T.includeCompact = -(R.root a).comp T.includeCompact
    rw [hn,LinearMap.neg_comp]
  rw [hi,map_neg] at hh
  exact (not_lt_of_ge ha) (neg_pos.mp hh)

open CategoryTheory Langlands.HarishChandra ABPTV
variable [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}

def compactBorelInput (hX : Simple X)
    (hτ : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction τ)
    (hμ : D.IsHighestWeight τ μ) : BottomLayerInput T X where
  lowestType := τ
  weight := μ
  lambdaA := μ + D.rho
  irreducible := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hX
  lowest := hτ
  highest := hμ
  dominant := by
    constructor
    · apply D.realOnImaginary_of_coroots hall
      intro a ha
      obtain ⟨m,hm⟩ := hμ.coroot_nat hD _ ((D.compactRoots_positive hall a).mp ha)
      rw [hm,Complex.natCast_im]
    intro a ha
    obtain ⟨m,hm⟩ := hμ.coroot_nat hD a ha
    rw [hm,Complex.natCast_re]
    exact Nat.cast_nonneg _
  projection := D.compactBorel_projection hall hD hr T hμ
  contains := D.compactBorel_contains hall hD hr T hμ

end CompactWeightData
end ClassicalFPP
