import ClassicalFPP.GradingParabolic
import AlgebraicFPP.CompactFullCartan
import AlgebraicFPP.ImaginaryCompact
import AlgebraicFPP.CompatibleCartan

/-! The Borel parabolic determined by a compact highest weight chamber. -/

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

def borelElement : (C).h := D.compactLift hall (D.chamber hD).choose

theorem borelElement_re (a : (C).h.root) :
    (a.val (D.borelElement hall hD)).re = 2 * (a.val (C).positiveElement).re :=
  (D.chamber hD).choose_spec.2.2 (D.compactRoots hall a)

theorem borelElement_regular (a : (C).h.root) : (a.val (D.borelElement hall hD)).re ≠ 0 := by
  rw [D.borelElement_re]
  exact mul_ne_zero (by norm_num) ((C).regular a)

theorem borelElement_real (a : (C).h.root) : (a.val (D.borelElement hall hD)).im = 0 :=
  Complex.conj_eq_iff_im.mp (D.imaginary_root_real (D.compactRoots hall a)
    (D.chamber hD).choose_spec.1)

theorem compact_theta (hall : P.k = ⊤) (x : 𝔤) : (θ) x = x :=
  P.complexificationTheta_fixed (show x ∈ P.k by rw [hall]; trivial)

theorem stable_fullOfCompact : (C).h.map (θ).toLieHom = (C).h := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (θ) y ∈ (C).h
    rwa [compact_theta hall]
  · exact fun hx ↦ ⟨x,hx,compact_theta hall x⟩


variable (hr : Nonempty (D.fullOfCompact hall).h.root)
local notation "H" => D.borelElement hall hD

include hr in
theorem borelElement_negative : ∃ a : (C).h.root, (a.val (H)).re < 0 := by
  let R := (C).rootSystem
  let _ := R.indexNeg
  obtain ⟨a⟩ := hr
  rcases lt_or_gt_of_ne (D.borelElement_regular hall hD a) with h|h
  · exact ⟨a,h⟩
  refine ⟨-a,?_⟩
  change (R.root (-a) (H)).re < 0
  rw [show R.root (-a) = -R.root a from R.root_eq_neg_iff.mpr rfl,
    LinearMap.neg_apply,Complex.neg_re]
  exact neg_neg_of_pos h

def compactBorel : ProperThetaStableParabolic P (compactGradingStabilizer P (D.borelElement hall hD).val) :=
  properThetaStableParabolicOfGrading P (C) (H)
    (imaginary_compact_of_involutions _ _ (compact_theta hall _)
      (D.chamber hD).choose_spec.1)
    ((compactEquiv hall (H).val).property)
    (D.borelElement_real hall hD)
    (fun a ha ↦ by
      rw [D.borelElement_re]
      exact (mul_pos (by norm_num) (((C).rootBase_isPos_iff a).mp ha)).le)
    (D.borelElement_negative hall hD hr) (D.stable_fullOfCompact hall)

def compactBorelChambers :
    D.CompatibleChambers (B := compactGradingStabilizer P (D.borelElement hall hD).val) (D.compactBorel hall hD hr) where
  contains T := (D.compactLift hall T).property
  positive := D.positiveElement
  compact _ := Iff.rfl
  regular a _ := (C).regular a
  full a _ := (C).rootBase_isPos_iff a

end CompactWeightData
end ClassicalFPP
