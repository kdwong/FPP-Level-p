import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberEndHighestModule

/-! The positive factor of a detected irreducible end representation. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ} {L₀ : Type} [LieRing L₀] [LieAlgebra ℂ L₀]
  (φ : (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) ≃ₗ⁅ℂ⁆ L₀)
  (T : Type) [AddCommGroup T] [Module ℂ T] [LieRingModule L₀ T] [LieModule ℂ L₀ T]

variable [Module.Finite ℂ T]

/-- On an irreducible product with positive factor nontrivial and total
positive degree at most one, the positive highest weight is the first
fundamental weight. -/
theorem endPositiveHighest_of_degree (hi : LieModule.IsIrreducible ℂ L₀ T) :
    let R := (LieModule.toEnd ℂ L₀ T).comp φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    let Q := R.comp (LieHom.inr ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
    (∀ (ξ : Weight (m + 1)) (u : T), u ≠ 0 →
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
      (∑ j, ξ j) = 0 ∨ (∑ j, ξ j) = 1) →
    (¬ ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (u : T), P X u = 0) →
    ∃ (r : ℕ) (u : T), u ≠ 0 ∧
          (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
            minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) ∧
          (∀ X : minusculePositiveAlgebra m, P X.val u = 0) ∧
          (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
            minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) ∧
          (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) := by
  intro R P Q hdegree hnontrivial
  letI : LieModule.IsIrreducible ℂ L₀ T := hi
  letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ L₀ T
  obtain ⟨ξ, hξ, r, u, hu, hp, hpnil, hn, hnnil⟩ :=
    hCommutingHighest P Q (hEndModelActionsCommute φ T)
  rcases dominantRow_eq_zero_or_single_of_sum ξ hξ (hdegree ξ u hu hp) with hzero | hfirst
  · exact (hnontrivial (hEndZeroPositiveRowTrivial φ T hi ξ u hu hzero hp hpnil)).elim
  · have hweight : minusculeRowWeight
        (fun j : Fin (m + 1) ↦ ((Pi.single (0 : Fin (m + 1)) 1 : Weight (m + 1)) j : ℂ)) =
        minusculeSignedWeight (.inl (0 : Fin (m + 1))) := by
      simp [minusculeRowWeight, minusculeSignedWeight, Pi.single_apply, ite_smul]
    refine ⟨r, u, hu, ?_, hpnil, hn, hnnil⟩
    intro H
    have h := hp H
    rw [hfirst, hweight] at h
    exact h

end ClassicalFPP.SectionFive.Chamber
