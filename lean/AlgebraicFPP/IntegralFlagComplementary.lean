import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagActive
import AlgebraicFPP.SpinChamberOperators
import ClassicalFPP.SectionSixRankOne

/-! The complementary factor in the integral case. -/
noncomputable section
open Representation Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder


variable {R : IntegralDatum} {I : Finset (Fin R.f)}
local notation "V" => Fin R.blockNumber
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

local notation "J" => R.movingBlocks I

local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → V)

variable {K E : Type} [Group K] [AddCommGroup E] [Module ℂ E]
  (α : Representation ℂ K R.LargeSpace) (ρ : Representation ℂ K R.SmallSpace)
  (τ : Representation ℂ K E)
local notation "par" => SignedOrder.line R.exponents (J)

/-- The normalized operators at single-root crossings in compact coordinates. -/
structure WallActions (T : Operators (par)) : Prop where
  exchange : ∀ t a u (h : Forward (par t) a u), Adjacent a u →
    ∀ p q, Crosses a u p q → ∀ W : R.Wall I, (∀ z, W.root z = Wall.valueAt (R := R) p q z) →
      Function.Bijective (T.operator t a u h) ∨
        ∃ A : ℂ → T.W a →ₗ[ℂ] T.W u,
        T.operator t a u h = A (W.parameter t.val : ℂ) ∧
        Nonempty (Transition W α ρ τ A (W.parameter t.val : ℂ))
  absent : R.d = 0 → ∀ t a u (h : Forward (par t) a u), Adjacent a u →
    ∀ p q, Crosses a u p q → ax p = ax q →
      ∃ L : T.W a ≃ₗ[ℂ] T.W u, T.operator t a u h = L.toLinearMap

variable {α ρ τ}
theorem WallActions.complementary {T : Operators (par)}
    (hw : WallActions (I := I) α ρ τ T) {a : Grade R.blockNumber}
    (hs : Refines a R.exponents (J)) (t : Ray)
    (k : Grade R.blockNumber) (ha : Active (J) k (opposite a)) :
    R.MovingFactors I α ρ τ t.val
      (T.operator t k (opposite a) (ha.forward hs t.val t.property)) := by
  let H (u v : Grade R.blockNumber) := ∀ h : Forward (par t) u v,
    R.MovingFactors I α ρ τ t.val (T.operator t u v h)
  suffices hr : H k (opposite a) from hr (ha.forward hs t.val t.property)
  refine along_walls (fun p q ↦ w (SignedOrder.slope (J)) p < w (SignedOrder.slope (J)) q) H ?_ ?_ k _ ha
  · intro u v hact hadj h
    by_cases e : ∃ p q, Crosses u v p q
    · obtain ⟨p,q,hpq⟩ := e
      by_cases hd : ax p = ax q → 0 < R.d
      · obtain ⟨W,hW⟩ := Wall.active p q (hact p q hpq) hd
        rcases hw.exchange t u v h hadj p q hpq W hW with hB|⟨A,hA,⟨L⟩⟩
        · exact .change (LinearEquiv.ofBijective _ hB)
        · rw [hA]
          exact .factor W A L
      · push Not at hd
        obtain ⟨L,hL⟩ := hw.absent (Nat.eq_zero_of_le_zero hd.2) t u v h hadj p q hpq hd.1
        rw [hL]
        exact .change L
    · obtain ⟨L,hL⟩ := T.same t u v h (fun p q he ↦ e ⟨p,q,he⟩)
      rw [hL]
      exact .change L
  · intro u r v h₁ h₂ h₃ h₄ h
    have hu := Active.forward h₁ hs t.val t.property
    have hv := Active.forward h₂ hs t.val t.property
    rw [T.cocycle _ _ _ _ hu hv h]
    exact .comp (h₃ hu) (h₄ hv)

#print axioms WallActions.complementary
end ClassicalFPP.SectionSix.IntegralDatum
