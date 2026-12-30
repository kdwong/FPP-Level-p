import AlgebraicFPP.SpinAngularCoefficients

/-! A criterion for adjacent intertwiners in terms of evaluation on
vectors of the specified compact type. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
  ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.SignedOrder
open Axes CircleBlock
variable {c d : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

local notation "Ix" => Fin c ⊕ Fin c
local notation "ax" => (Sum.elim id id : Ix → Fin c)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {E : Type} [AddCommGroup E] [Module ℂ E]
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}

variable (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (τ : CompactType A) (u : Fin c → ℝ) (i j : Fin c ⊕ Fin c)
  (s : M →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E)
  (t : N →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E) (T : M →ₗ[ℂ] N)

/-- The normalized restrictions for an exchange, a short root, and a
change of sign without a short root. The fibre identifications allow
the two orientations of each circle weight to be normalized separately. -/
def WallValues : Prop :=
  (ax i ≠ ax j → ∃ (p : Pl (c+d)) (q : Pl c),
    ∀ n : ℤ, |n| ≤ 2 → ∃ a : E ≃ₗ[ℂ] E, ∀ v : Fin τ.dim → ℂ, v ≠ 0 →
      angularGenerator U τ.action p q v = (n : ℂ) • v →
      ∀ m, a (t (T m) v) =
        if |n| = 2 then ratio (w u j - w u i) • s m v else s m v) ∧
  (ax i = ax j → 0 < d → ∃ p : Pl (c+d), ∀ z, HalfAngular z →
    ∃ a : E ≃ₗ[ℂ] E, ∀ v : Fin τ.dim → ℂ, endGenerator U τ.action p v = z • v →
      ∀ m, a (t (T m) v) = s m v) ∧
  (ax i = ax j → d = 0 → Function.Bijective T)

theorem factors_of_wall_values
    (h₁ : LineDecomposition U τ) (h₂ : EndDecomposition U τ)
    (hrev : ∀ p q, ∃ p' q', angularGenerator U τ.action p' q' = -angularGenerator U τ.action p q)
    (hs : Function.Injective s) (h : WallValues U τ u i j s t T)
    (hu : w u i ≤ w u j) : Factors (WallBranch U τ u i j) T := by
  by_cases e : ax i = ax j
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · exact .equiv (LinearEquiv.ofBijective _ (h.2.2 e hd))
    obtain ⟨p,hp⟩ := h.2.1 e hd
    have hy := end_coefficients (T := T) (r := w u j) s t hs h₂ p hp
    exact hy.factors (.inr ⟨e,hd,.inl (bottom_normalized _),rfl⟩) False.elim
  obtain ⟨p,q,hpq⟩ := h.1 e
  have hy := exchange_coefficients (T := T) (r := w u j - w u i)
    s t hs h₁ p q (hrev p q) (by simpa only [Complex.ofReal_sub] using hpq)
  exact hy.factors (.inl ⟨e,.inl (bottom_normalized _),rfl⟩)
    (fun h' ↦ ⟨sub_nonneg.mpr hu,.inl ⟨e,h'.upper_branch,rfl⟩⟩)

end ClassicalFPP.SectionSeven.SignedOrder
