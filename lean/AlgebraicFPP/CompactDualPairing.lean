import AlgebraicFPP.CartanTwistCriterion
import AlgebraicFPP.CartanTwistedSimple

/-! The compact real form pairing and the twisted Hermitian dual. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{0} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

variable (hr : P.AdjointDefinedOverReal)


local notation "γ" => P.pairCoordinatesConjugation hr
local notation "D" => restrictedHermitianDual (V) (γ) R.separates P.preservesBracket
local notation "ev" => restrictedHermitianEvaluation (V) (γ) R.separates P.preservesBracket

open ClassicalFPP.SectionSeven

/-- Evaluation of a nonzero map into the Cartan twist of the Hermitian
dual produces a nonzero invariant pairing for the compact real form. -/
theorem compactRealFormPairing_of_twisted_dual_map
    (f : X.obj.V →ₗ[ℂ] (D).V) (hf : f ≠ 0)
    (hc : (D).coaction.coact.comp f = (f.rTensor (A)).comp (V).coaction.coact)
    (hl : ∀ (x : g₀) v, f (X.obj.lieAction (1 ⊗ₜ[ℝ] x) v) =
      (D).action (1 ⊗ₜ[ℝ] P.theta x) (f v)) : HasCompactRealFormPairing (P := P) X := by
  let b := (LinearMap.comp (ev) f).flip
  have he (v w : X.obj.V) : b v w = ev (f w) v := rfl
  refine ⟨b, ?_, ?_, ?_⟩
  · intro hz
    apply hf
    apply LinearMap.ext
    intro w
    apply restrictedHermitianEvaluation_injective (V) (γ) R.separates P.preservesBracket
    apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply, map_zero, ← he, hz]
    rfl
  · intro k v w
    let p := toConv (complexPoint A₀ k)
    have hp : (γ).coordinate.point p = p := complexificationConjugation_fixed_realPoint k
    have hk := atPoint_natural p.ofConv f hc.symm w
    change b (atPoint p.ofConv (V).coaction v) (atPoint p.ofConv (V).coaction w) = b v w
    rw [he, ← hk, restrictedHermitianDual_atPoint, ← atPoint_convMul,
      (γ).coordinate.point_inv, hp, inv_mul_cancel, atPoint_convOne, he]
  · intro x v w
    have hx : (γ).lie ((1 : ℂ) ⊗ₜ[ℝ] x) = (1 : ℂ) ⊗ₜ[ℝ] x := by
      change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] x) = _
      simp only [complexificationConjugation_tmul, map_one]
    rw [he, he, hl, P.isCartan.1 x, restrictedHermitianDual_action_apply, hx]
    exact add_neg_cancel _

/-- A simple module is self-dual for the compact real form if it is
isomorphic to the Cartan twist of its restricted Hermitian dual. -/
theorem compactRealFormPairing_of_compactDualIso (hs : Simple X)
    (h : CartanEquivariant P) (e : (V) ≅ twisted h (D)) :
    HasCompactRealFormPairing (P := P) X := by
  let f := linearMap e.hom
  refine compactRealFormPairing_of_twisted_dual_map X hr f ?_ ?_ ?_
  · let : Nontrivial X.obj.V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs).1
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
    intro hz
    apply hv
    apply injective_of_mono e.hom
    change f v = f 0
    rw [hz]
    rfl
  · have he := (morphism_intertwines e.hom).2
    rw [twisted_coact] at he
    exact he
  · intro x v
    have he := (morphism_intertwines e.hom).1 ((1 : ℂ) ⊗ₜ[ℝ] x) v
    change f (X.obj.lieAction (1 ⊗ₜ[ℝ] x) v) =
      (D).action (complexificationLieEquiv P.theta (1 ⊗ₜ[ℝ] x)) (f v) at he
    rw [complexificationLieEquiv_tmul] at he
    exact he

end ClassicalFPP.ABPTV
