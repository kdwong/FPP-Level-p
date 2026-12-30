import AlgebraicFPP.HCRealPointHermitianPairForm
import ClassicalFPP.RationalHermitianForm

/-! Invariance for the compact real form and the restricted Hermitian dual. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{u} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

/-- A nonzero invariant sesquilinear form for the compact real form.
The infinitesimal condition is skew adjointness on the fixed algebra
and self adjointness on the negative eigenspace of the Cartan involution.
No definiteness or Hermitian symmetry is imposed. -/
def HasCompactRealFormPairing : Prop :=
  ∃ b : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, b ≠ 0 ∧
    (∀ (k : A₀ →ₐ[ℝ] ℝ) v w, b (actAtRealPoint R X k v) (actAtRealPoint R X k w) = b v w) ∧
    ∀ (x : g₀) v w, b (X.obj.lieAction (1 ⊗ₜ[ℝ] x) v) w +
      b v (X.obj.lieAction (1 ⊗ₜ[ℝ] P.theta x) w) = 0

variable (hr : P.AdjointDefinedOverReal)
  (hd : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))

local notation "γ" => P.pairCoordinatesConjugation hr
local notation "D" => restrictedHermitianDual (V) (γ) R.separates P.preservesBracket
local notation "ev" => restrictedHermitianEvaluation (V) (γ) R.separates P.preservesBracket

include hd in
/-- Invariance for the compact real form gives a nonzero compact
intertwiner to the restricted Hermitian dual. It intertwines the real
Lie algebra actions with precisely one Cartan involution. -/
theorem exists_cartan_twisted_dual_map (h : HasCompactRealFormPairing (P := P) X) :
    ∃ f : X.obj.V →ₗ[ℂ] (D).V, f ≠ 0 ∧
      (D).coaction.coact.comp f = (f.rTensor (A)).comp (V).coaction.coact ∧
      ∀ (x : g₀) v, f (X.obj.lieAction (1 ⊗ₜ[ℝ] x) v) =
        (D).action (1 ⊗ₜ[ℝ] P.theta x) (f v) := by
  obtain ⟨b, hb, hk, hl⟩ := h
  have hpoints (p : WithConv ((A) →ₐ[ℂ] ℂ)) (v w : X.obj.V) :
      b (atPoint ((γ).coordinate.point p).ofConv (V).coaction v)
        (atPoint p.ofConv (V).coaction w) = b v w :=
    hermitian_at_complexPoints_of_realPoints (V).coaction b hd hk R.separates p v w
  have heq (p : WithConv ((A) →ₐ[ℂ] ℂ)) (w v : X.obj.V) :
      hermitianDualMap b (atPoint p.ofConv (V).coaction w) v =
        hermitianDualMap b w (atPoint ((γ).coordinate.point p⁻¹).ofConv (V).coaction v) := by
    have he := hpoints p (atPoint ((γ).coordinate.point p⁻¹).ofConv (V).coaction v) w
    rw [(γ).coordinate.point_inv, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at he
    simpa only [hermitianDualMap_apply, (γ).coordinate.point_inv] using he
  letI := (V).coaction
  letI := (D).coaction
  let F := restrictedHermitianLift (V) (γ) R.separates (V).coaction P.preservesBracket
    (hermitianDualMap b) heq
  have hF (v w : X.obj.V) : ev (F.toLinearMap w) v = b v w :=
    restrictedHermitianLift_evaluation (V) (γ) R.separates (V).coaction P.preservesBracket
      (hermitianDualMap b) heq w v
  refine ⟨F.toLinearMap, ?_, F.map_coact.symm, ?_⟩
  · intro hzero
    apply hb
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    rw [← hF, hzero]
    change ev (0 : (D).V) v = 0
    rw [map_zero]
    rfl
  · intro x w
    apply restrictedHermitianEvaluation_injective (V) (γ) R.separates P.preservesBracket
    apply LinearMap.ext
    intro v
    have hx : (γ).lie ((1 : ℂ) ⊗ₜ[ℝ] P.theta x) = (1 : ℂ) ⊗ₜ[ℝ] P.theta x := by
      change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] P.theta x) = _
      simp only [complexificationConjugation_tmul, map_one]
    rw [restrictedHermitianDual_action_apply, hx, hF, hF]
    have hz := hl (P.theta x) v w
    rw [P.isCartan.1 x] at hz
    exact eq_neg_of_add_eq_zero_right hz

end ClassicalFPP.ABPTV
