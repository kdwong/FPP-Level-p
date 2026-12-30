import AlgebraicFPP.Symplectic.IntertwiningTensor
import AlgebraicFPP.Symplectic.IntertwiningPoints
import ClassicalFPP.PairCategory
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Compact point actions in the algebraic Harish–Chandra category. -/

noncomputable section
open CategoryTheory Module ClassicalFPP.RationalComodule
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity

section
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [R : P.Presentation]
  {X Y : Representations.{0} P}

/-- The complex compact points act with finite multiplicities on a
Harish–Chandra module, including when the compact group is disconnected. -/
theorem of_harishChandra (hX : X.IsHarishChandra) :
    Admissible (fun p ↦ atPoint p X.coaction) :=
  of_comodule R.separates X.coaction fun V _ _ _ c ↦ X.finite_compactHom hX V c

/-- Restriction along a joint module isomorphism preserves compact multiplicities. -/
theorem of_iso (e : X ≅ Y) (hY : Admissible (fun p ↦ atPoint p Y.coaction)) :
    Admissible (fun p ↦ atPoint p X.coaction) := by
  have hinj : Function.Injective (Representations.linearMap e.hom) := by
    apply Function.LeftInverse.injective (g := Representations.linearMap e.inv)
    intro x
    exact LinearMap.congr_fun (congrArg Representations.linearMap e.hom_inv_id) x
  refine hY.of_inclusion _ (Representations.linearMap e.hom) hinj fun p ↦ ⟨p, fun x ↦ ?_⟩
  exact (atPoint_natural p _ (Representations.morphism_intertwines e.hom).2.symm x).symm

end

/-- The two strings of degrees of a discrete plane are distinguished
by their values at the diagonal element with first eigenvalue two. -/
def planeValue (k : ℕ) (u : Bool × ℕ) : ℂ :=
  (if u.1 then (2 : ℂ) else (2 : ℂ)⁻¹) ^ (k + 2 * u.2)

theorem planeValue_injective (k : ℕ) (hk : 0 < k) : Function.Injective (planeValue k) := by
  let d (u : Bool × ℕ) : ℤ := if u.1 then (k : ℤ) + 2 * u.2 else -((k : ℤ) + 2 * u.2)
  have h (u : Bool × ℕ) : planeValue k u = (2 : ℂ) ^ d u := by
    have he : (k : ℤ) + 2 * u.2 = ((k + 2 * u.2 : ℕ) : ℤ) := by push_cast; rfl
    cases hu : u.1 <;> simp only [planeValue, d, hu, Bool.false_eq_true, if_false, if_true, he,
      zpow_neg, zpow_natCast, inv_pow]
  intro u v he
  rw [h, h] at he
  have hp : (2 : ℝ) ^ d u = (2 : ℝ) ^ d v := by
    simpa only [norm_zpow, Complex.norm_ofNat] using congrArg norm he
  have hd := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hp
  apply Prod.ext <;> cases hu : u.1 <;> cases hv : v.1 <;>
    simp only [d, hu, hv, Bool.false_eq_true, if_false, if_true] at hd ⊢ <;> omega

end ClassicalFPP.CompactMultiplicity
