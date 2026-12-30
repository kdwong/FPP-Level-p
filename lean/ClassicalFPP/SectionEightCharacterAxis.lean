import ClassicalFPP.SectionEightInducingAxis
import ClassicalFPP.SectionEightDeterminantAction
import ClassicalFPP.SectionEightPlaneActions
import ClassicalFPP.SectionEightSplitPlane
import AlgebraicFPP.CharacterCoefficient

/-! Evaluation of the action on the inducing character inside a Harish-Chandra submodule. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℝ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV Areas
variable [R : P.pairCoordinates.Presentation] {M : HC.{0} R.pair}
  (F : CharacterCoefficient R M)
  (hF : ∀ Y : C.splitParabolic hd, ∀ w, F.value (M.obj.lieAction Y.val w) =
    C.inducingDifferential hd T hδ (t:ℂ) x Y * F.value w)
  (hc : ∀ Y : P.k, M.obj.lieAction Y.val F.vector =
    C.determinantTrace (t:ℂ) Y.val • F.vector)
local notation "α" => C.inducingDifferential hd T hδ (t:ℂ) x
local notation "ρ" => M.obj.lieAction

include hF hc in
theorem character_axis (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (j : I) :
    F.value ((ρ) (if ε = 1 then C.splitPositive hd j else C.splitNegative hd j) F.vector) =
      (planeCoefficients (1/2 + δ + ε*t) x j : ℂ) := by
  have hs : (ρ) ((C.splitCoroot hd j : P.k) : 𝔤) F.vector = (2*(t:ℂ)) • F.vector := by
    rw [hc,C.determinant_diagonal,splitCoroot,C.planeCoroot_trace,mul_comm]
  have ha (v : M.obj.V) : F.value ((ρ) (C.splitAxis hd j) v) =
      (2 * shiftedExponent δ x j) • F.value v := by
    rw [← C.inducing_axis hd T hδ (t:ℂ),smul_eq_mul]
    exact hF (C.parabolicAxis hd j) v
  let U : q := ⟨C.raisingPlane hd j,C.raisingPlane_mem hd j⟩
  obtain ⟨he,hf⟩ := plane_evaluation (ρ) F.value (C.split_triple hd j) ha
    ((α) U • (LinearMap.id : Module.End ℂ ℂ)) (fun v ↦ by
      rw [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul]
      exact hF U v) F.vector hs
  rcases hε with rfl|rfl
  · rw [if_pos rfl,he,F.normalized,smul_eq_mul,mul_one,shiftedExponent,planeCoefficients]
    push_cast
    ring
  rw [if_neg (by norm_num : (-1:ℝ) ≠ 1),hf,F.normalized,smul_eq_mul,mul_one,
    shiftedExponent,planeCoefficients]
  push_cast
  ring

end ClassicalFPP.SectionEight.StarCoordinates
