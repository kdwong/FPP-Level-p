import AlgebraicFPP.SpinActiveWalls
import AlgebraicFPP.SpinCrossedIntegral

/-! The complementary operator is a product of the required local factors. -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

open Axes Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (τ : CompactType A)

/-- Compact multiplicity spaces and the regular cocycle on forward
chamber changes. The space at each chamber is identified along the ray. -/
structure Operators (e : Ray → Fin c → ℝ) where
  W : Grade c → Type
  [add : ∀ a, AddCommGroup (W a)]
  [space : ∀ a, Module ℂ (W a)]
  [finite : ∀ a, FiniteDimensional ℂ (W a)]
  operator : ∀ t a b, Forward (e t) a b → W a →ₗ[ℂ] W b
  cocycle : ∀ t a u b (h₁ : Forward (e t) a u) (h₂ : Forward (e t) u b)
    (h₃ : Forward (e t) a b), operator t a b h₃ =
      (operator t u b h₂).comp (operator t a u h₁)
  same : ∀ t a b (h : Forward (e t) a b), (∀ p q, ¬Crosses a b p q) →
    ∃ L : W a ≃ₗ[ℂ] W b, operator t a b h = L.toLinearMap

attribute [instance] Operators.add Operators.space Operators.finite

/-- Restriction to a single root, in the compact coordinates of
the given representation. -/
def OnWalls {e : Ray → Fin c → ℝ} (T : Operators e) : Prop :=
  ∀ t a b (h : Forward (e t) a b), Adjacent a b →
    ∀ p q, Crosses a b p q →
      Factors (WallBranch U τ (e t) p q) (T.operator t a b h)

def line (x : Fin c → ℝ) (I : Finset (Fin c)) (t : Ray) : Fin c → ℝ :=
  move I x t.val

theorem OnWalls.complementary {T : Operators (line x I)}
    (hw : OnWalls U τ T) {a : Grade c} (hs : Refines a x I)
    (t : Ray) (b : Grade c) (ha : Active I b (opposite a)) :
    Factors (ProjectedLineFactor U τ d x I t.val)
      (T.operator t b (opposite a) (ha.forward hs t.val t.property)) := by
  let R (u v : Grade c) := ∀ h : Forward (line x I t) u v,
    Factors (ProjectedLineFactor U τ d x I t.val) (T.operator t u v h)
  suffices hr : R b (opposite a) from hr (ha.forward hs t.val t.property)
  refine along_walls (fun p q ↦ w (slope I) p < w (slope I) q) R ?_ ?_ b _ ha
  · intro u v hact hadj h
    by_cases e : ∃ p q, Crosses u v p q
    · obtain ⟨p,q,hpq⟩ := e
      exact (hw t u v h hadj p q hpq).imp (wall_projected U τ x I t.val p q (hact p q hpq))
    · obtain ⟨L,hL⟩ := T.same t u v h (fun p q he ↦ e ⟨p,q,he⟩)
      rw [hL]
      exact .equiv L
  · intro u r v h₁ h₂ h₃ h₄ h
    have hu := Active.forward h₁ hs t.val t.property
    have hv := Active.forward h₂ hs t.val t.property
    rw [T.cocycle _ _ _ _ hu hv h]
    exact .comp (h₄ hv) (h₃ hu)

end ClassicalFPP.SectionSeven.SignedOrder
