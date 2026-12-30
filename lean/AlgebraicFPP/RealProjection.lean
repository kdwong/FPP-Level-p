import AlgebraicFPP.RealAngularParabolic
import AlgebraicFPP.RealDominantProjection
import ClassicalFPP.CompactBottomCartan

/-! On the connected real special linear group a row of length zero
contributes a negative coordinate before projection. The coordinate is
zero after projection, just as for a row of length one. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem real_weight (hn : 2 ≤ n ∨ odd = true) (v : Fin n → ℝ) :
    D.RealOnImaginary (weight C.q v) := by
  intro T Y hY
  rw [weight_eval,Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := C.coordinate_reality hn i T Y hY
  rw [x,C.axis_eval] at hi
  rw [Complex.mul_im,Complex.ofReal_im,hi,zero_mul,mul_zero,add_zero]


theorem compactShift_antitone (odd : Bool) :
    Antitone (compactShift (n := n) odd) := by
  intro i j hij
  unfold compactShift
  linarith [planeOrder_anti.antitone hij]

theorem compactShift_nonneg (odd : Bool) (i : Fin n) : 0 ≤ compactShift odd i := by
  have hi : 1 ≤ planeOrder i := by
    unfold planeOrder
    exact_mod_cast (show 1 ≤ n - i.val by omega)
  unfold compactShift
  linarith [Nat.cast_nonneg (α := ℝ) odd.toNat]

variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hv : Antitone v) (hp : ∃ i, 1 < v i)
variable (T : BottomLayerCartan (B := compactGradingStabilizer P (C.grading v).val) D
  (C.parabolic hD hn hv hp))

theorem compact_inclusion : T.includeCompact = C.diagonalInclusion := by
  ext X : 1
  exact Subtype.ext (T.include_eq X)

theorem dominant_weight {w : Fin n → ℝ} (hw : Antitone w) (hw' : ∀ i, 0 ≤ w i) :
    T.Dominant (fun _ ↦ True) (weight C.q w) := by
  refine ⟨C.real_weight hn w,?_⟩
  intro a _ ha
  unfold BottomLayerCartan.root
  rw [C.compact_inclusion hD hn hv hp T]
  exact C.nonnegative_restriction hD hn hp.choose hw hw' a ha

theorem isLambdaA (h₀ : ∀ i, 0 ≤ v i) :
    T.IsLambdaA (weight C.q v) (weight C.q (shiftedRow v)) := by
  constructor
  · rw [C.compact_shift,← map_add]
    exact C.dominant_weight hD hn hv hp T
      (fun _ _ h ↦ add_le_add (hv h) (compactShift_antitone odd h))
      (fun i ↦ add_nonneg (h₀ i) (compactShift_nonneg odd i))
  have hs : weight C.q v + 2 • D.rho - T.rho (fun _ ↦ True) =
      weight C.q (v - fun _ ↦ 1) := by
    unfold BottomLayerCartan.rho BottomLayerCartan.root
    rw [C.compact_inclusion hD hn hv hp T]
    refine Eq.trans ?_ (C.parameter_shift v)
    apply congrArg (fun w ↦ weight C.q v + 2 • D.rho - w)
    apply congrArg (fun w : Module.Dual ℂ D.h ↦ (1 / 2 : ℂ) • w)
    apply Finset.sum_congr
    · ext a
      simp only [Finset.mem_filter]
      rfl
    · intro a _
      rfl
  rw [hs]
  refine ⟨C.dominant_weight hD hn hv hp T (shiftedRow_antitone hv) (shiftedRow_nonneg v), ?_⟩
  intro η hη
  refine C.projection_minimum hD hn v η (C.dominant_axis η ?_)
  intro a ha
  have H := hη.2 a trivial ha
  unfold BottomLayerCartan.root at H
  rw [C.compact_inclusion hD hn hv hp T] at H
  exact H

theorem contains_parameter :
    T.ContainsLambdaAParabolic (weight C.q (shiftedRow v)) := by
  intro a ha
  unfold BottomLayerCartan.root at ha
  rw [C.compact_inclusion hD hn hv hp T] at ha
  obtain ⟨i,j,_,he⟩ := C.fullCoordinates.roots a
  have hl := (C.pairing_iff hD hn hp.choose (shiftedRow v) a i j he).mp ha
  change 0 ≤ (C.fullCartan.rootSystem.root a (C.grading v)).re
  rw [he,LinearMap.sub_apply,C.grading_entry,C.grading_entry,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_re,sub_nonneg,plane_half,plane_half]
  exact div_le_div_of_nonneg_right hl (by norm_num)


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
