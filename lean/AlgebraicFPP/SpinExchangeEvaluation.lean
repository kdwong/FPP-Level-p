import AlgebraicFPP.SpinAdjacentRatio
import AlgebraicFPP.SpinAngularDifferential

/-! An exchange of two lines, normalized on the least angular types. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule ClassicalFPP.CompactFactor
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionSix Axes CircleBlock

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {X Y : Representations.{0} P.pairCoordinates}

local notation "𝔤" => ℂ ⊗[ℝ] g

/-- On opposite parabolics in an $\mathfrak{sl}_2$ subgroup, the split
coroot acts after evaluation by $z+1$ and $z-1$. Normalization is imposed
only on the weights $0,1,-1$, independently of the detecting type. -/
def NormalizedExchange (D : 𝔤) (z : ℝ) (L : X.V →ₗ[ℂ] E) (R : Y.V →ₗ[ℂ] E)
    (T : X ⟶ Y) : Prop :=
  (∃ h e f : 𝔤, IsSl2Triple h e f ∧ rotation e f = D ∧
    (∀ v, L (X.action h v) = ((z : ℂ) + 1) • L v) ∧
    (∀ v, L (X.action e v) = 0) ∧
    (∀ v, R (Y.action h v) = ((z : ℂ) - 1) • R v) ∧
    (∀ v, R (Y.action f v) = 0)) ∧
    ∀ n : ℤ, |n| ≤ 1 → ∃ a : E ≃ₗ[ℂ] E, ∀ v, X.action D v = (n : ℂ) • v →
      a (R (Representations.linearMap T v)) = L v

theorem NormalizedExchange.weights {D : 𝔤} {z : ℝ} {L : X.V →ₗ[ℂ] E}
    {R : Y.V →ₗ[ℂ] E} {T : X ⟶ Y} (h : NormalizedExchange (P := P) D z L R T)
    (hz : 0 ≤ z) (n : ℤ) (hn : |n| ≤ 2) :
    ∃ a : E ≃ₗ[ℂ] E, ∀ v, X.action D v = (n : ℂ) • v →
      a (R (Representations.linearMap T v)) =
        if |n| = 2 then ratio z • L v else L v := by
  by_cases h₂ : |n| = 2
  · obtain ⟨⟨H,e,f,tr,rfl,hH,he,hH',hf⟩,hb⟩ := h
    obtain ⟨a,ha⟩ := hb 0 (by simp)
    have h₀ (v) (hv : X.action (rotation e f) v = 0) :
        a (R (Representations.linearMap T v)) = L v :=
      ha v (by simpa only [Int.cast_zero,zero_smul] using hv)
    have hne : (z : ℂ) + 1 ≠ 0 := by exact_mod_cast (show z + 1 ≠ 0 by linarith)
    have hd : n = 2 ∨ n = -2 := by
      rw [abs_eq_max_neg] at h₂
      omega
    refine ⟨a,fun v hv ↦ ?_⟩
    rw [if_pos h₂]
    have hT := (Representations.morphism_intertwines T).1
    rcases hd with rfl | rfl
    · exact adjacent_ratio X.action Y.action (Representations.linearMap T) hT L R a
        tr hne hH he hH' hf h₀ (v := v) (Or.inl (rfl : (1 : ℂ) = 1)) (by simpa using hv)
    · exact adjacent_ratio X.action Y.action (Representations.linearMap T) hT L R a
        tr hne hH he hH' hf h₀ (v := v) (Or.inr (rfl : (-1 : ℂ) = -1)) (by simpa using hv)
  · simpa only [if_neg h₂] using h.2 n (by omega)

end ClassicalFPP.SectionSeven.SignedOrder
