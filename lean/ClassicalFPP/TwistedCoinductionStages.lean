import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import Mathlib.RepresentationTheory.Coinduced

/-! The character in stages for coinduction. -/
noncomputable section
namespace Langlands.RealCoveringGroups
open Representation

variable {B P G V : Type*} [Group B] [Group P] [Group G] [AddCommGroup V] [Module ℂ V]

variable (φ : B →* P) (ψ : P →* G) (χ : P →* ℂˣ) (σ : Representation ℂ B V)

/-- Induction in stages with an intermediate character is coinduction from
the original subgroup with the restricted character in the inducing action.
-/
def coinducedTwistedTransitivity :
    (coind ψ (scalarCharacterTwist χ (coind φ σ))).Equiv
      (coind (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ)) := by
  let e : coindV ψ (scalarCharacterTwist χ (coind φ σ)) ≃ₗ[ℂ]
      coindV (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ) := {
    toFun := fun F ↦ ⟨fun g ↦ (F.val g).val 1, by
      intro b g
      have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property (φ b) g)
      change (F.val (ψ (φ b) * g)).val 1 = (χ (φ b) : ℂ) • (F.val g).val (1 * φ b) at h
      rw [one_mul] at h
      exact h.trans (congrArg ((χ (φ b) : ℂ) • ·) (by
        simpa only [mul_one] using (F.val g).property b 1))⟩
    invFun := fun f ↦ ⟨fun g ↦ ⟨fun p ↦ (↑((χ p)⁻¹) : ℂ) • f.val (ψ p * g), by
      intro b p
      have hf := f.property b (ψ p * g)
      change f.val (ψ (φ b) * (ψ p * g)) =
        (χ (φ b) : ℂ) • σ b (f.val (ψ p * g)) at hf
      change (↑((χ (φ b * p))⁻¹) : ℂ) • f.val (ψ (φ b * p) * g) =
        σ b ((↑((χ p)⁻¹) : ℂ) • f.val (ψ p * g))
      rw [ψ.map_mul, mul_assoc, hf, map_smul, χ.map_mul, mul_inv_rev, Units.val_mul,
        smul_smul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩, by
      intro p g
      apply Subtype.ext
      funext q
      change (↑((χ q)⁻¹) : ℂ) • f.val (ψ q * (ψ p * g)) =
        (χ p : ℂ) • ((↑((χ (q * p))⁻¹) : ℂ) • f.val (ψ (q * p) * g))
      have hχ : χ p * ((χ p)⁻¹ * (χ q)⁻¹) = (χ q)⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [ψ.map_mul, mul_assoc, χ.map_mul, mul_inv_rev, smul_smul,
        ← Units.val_mul, hχ]⟩
    left_inv := by
      intro F
      apply Subtype.ext
      funext g
      apply Subtype.ext
      funext p
      have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property p g)
      change (F.val (ψ p * g)).val 1 = (χ p : ℂ) • (F.val g).val (1 * p) at h
      change (↑((χ p)⁻¹) : ℂ) • (F.val (ψ p * g)).val 1 = (F.val g).val p
      rw [h, one_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    right_inv := by
      intro f
      apply Subtype.ext
      funext g
      change (↑((χ 1)⁻¹) : ℂ) • f.val (ψ 1 * g) = f.val g
      simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact Representation.Equiv.mk e (fun _ ↦ rfl)

/-- The isomorphism evaluates at the intermediate identity.
-/
@[simp] theorem coinducedTwistedTransitivity_apply
    (F : coindV ψ (scalarCharacterTwist χ (coind φ σ))) (g : G) :
    (coinducedTwistedTransitivity φ ψ χ σ F).val g = (F.val g).val 1 := rfl

/-- Evaluation away from the intermediate identity includes the
normalizing character on the intermediate group.
-/
theorem coinducedTwistedTransitivity_eval
    (F : coindV ψ (scalarCharacterTwist χ (coind φ σ))) (p : P) (g : G) :
    (F.val g).val p =
      (↑((χ p)⁻¹) : ℂ) • (coinducedTwistedTransitivity φ ψ χ σ F).val (ψ p * g) := by
  have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property p g)
  change (F.val (ψ p * g)).val 1 = (χ p : ℂ) • (F.val g).val (1 * p) at h
  rw [coinducedTwistedTransitivity_apply, h, one_mul, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

end Langlands.RealCoveringGroups
