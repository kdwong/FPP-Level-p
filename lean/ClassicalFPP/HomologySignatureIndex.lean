import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section

open QuadraticForm

namespace ClassicalFPP

variable {F V W : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  (Q : QuadraticForm F V) (H : QuadraticForm F W)
  (S : Submodule F V) (f : S →ₗ[F] W)
  (hf : ∀ x : S, H (f x) = Q x.val)

include hf in
private theorem sigPos_le_of_formTransfer :
    sigPos Q + Module.finrank F S ≤ sigPos H + Module.finrank F V := by
  obtain ⟨P, hp, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  let J := P ⊓ S
  let φ : J →ₗ[F] W := f.comp (Submodule.inclusion inf_le_right)
  have hQ (x : J) (hx : x ≠ 0) : 0 < Q x.val := by
    have hne : (⟨x.val, x.property.1⟩ : P) ≠ 0 :=
      fun h ↦ hx (Subtype.ext (congrArg (fun z : P ↦ z.val) h))
    exact hpos _ hne
  have hφ (x : J) : H (φ x) = Q x.val := hf ⟨x.val, x.property.2⟩
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro x hx
    by_contra hne
    have hh := hQ x hne
    rw [← hφ x, hx, map_zero] at hh
    exact lt_irrefl _ hh
  have hr : (H.restrict (LinearMap.range φ)).PosDef := by
    intro y hy
    obtain ⟨x, hx⟩ := y.property
    have hne : x ≠ 0 := by
      intro hz
      apply hy
      apply Subtype.ext
      rw [← hx, hz, map_zero]
      rfl
    change 0 < H y.val
    rw [← hx, hφ]
    exact hQ x hne
  have hb := le_sigPos_of_posDef H hr
  have he := LinearEquiv.finrank_eq (LinearEquiv.ofInjective φ hi)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq P S
  have ht := (P ⊔ S).finrank_le
  change Module.finrank F ↥(P ⊔ S) + Module.finrank F J =
    Module.finrank F P + Module.finrank F S at hs
  omega

/-- A linear map preserving quadratic forms preserves both inertia indices as
inequalities. No nondegeneracy or injectivity hypothesis is required. -/
theorem signature_indices_le_of_formPreserving
    (f : V →ₗ[F] W) (hf : ∀ x, H (f x) = Q x) :
    sigPos Q ≤ sigPos H ∧ sigNeg Q ≤ sigNeg H := by
  have hp := sigPos_le_of_formTransfer Q H ⊤
    (f.comp (⊤ : Submodule F V).subtype) (fun x ↦ hf x)
  have hn := sigPos_le_of_formTransfer (-Q) (-H) ⊤
    (f.comp (⊤ : Submodule F V).subtype) (fun x ↦ congrArg Neg.neg (hf x))
  exact ⟨by simpa only [finrank_top, add_le_add_iff_right] using hp,
    by simpa only [sigPos_neg, finrank_top, add_le_add_iff_right] using hn⟩

include hf in
/-- In an isotropic reduction, both inertia indices decrease by the dimension
of the isotropic subspace. The dimension equations describe the orthogonal
subspace and its quotient, respectively. -/
theorem signature_indices_of_isotropic_reduction
    (hQ : Q.radical = ⊥) (hH : H.radical = ⊥) (d : ℕ)
    (hS : Module.finrank F S + d = Module.finrank F V)
    (hW : Module.finrank F W + 2 * d = Module.finrank F V) :
    sigPos Q = sigPos H + d ∧ sigNeg Q = sigNeg H + d := by
  have hp := sigPos_le_of_formTransfer Q H S f hf
  have hn := sigPos_le_of_formTransfer (-Q) (-H) S f
    (fun x ↦ congrArg Neg.neg (hf x))
  rw [sigPos_neg, sigPos_neg] at hn
  have hv := sigPos_add_sigNeg_add_radical (Q := Q)
  have hw := sigPos_add_sigNeg_add_radical (Q := H)
  rw [hQ, finrank_bot, add_zero] at hv
  rw [hH, finrank_bot, add_zero] at hw
  omega

end ClassicalFPP
