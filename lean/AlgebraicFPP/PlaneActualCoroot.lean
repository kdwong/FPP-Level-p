import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualRoot

/-! The coroot of a joint weight in coordinates of common Killing length. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

/-- Coordinates of the restricted gradient up to its common metric factor. -/
def vectorOf (β : (Fin r → ℝ) → ℝ) (i : Fin r) : ℝ := β (Pi.single i 1)

def squareNorm (β : (Fin r → ℝ) → ℝ) : ℝ := ∑ i, vectorOf β i * vectorOf β i

def corootOf (β : (Fin r → ℝ) → ℝ) (i : Fin r) : ℝ := (2 / squareNorm β) * vectorOf β i

theorem expand_eigenvalue (i : Spaces r) (z : Fin r → ℝ) :
    ∑ p, z p * eigenvalue (Pi.single p 1) i = eigenvalue z i := by
  rcases i with _|(i|i) <;> simp [eigenvalue,Pi.single_apply]

variable {F} {β : (Fin r → ℝ) → ℝ}

theorem Joint.evaluate (h : F.Joint β) (z : Fin r → ℝ) :
    ∑ i, z i * vectorOf β i = β z := by
  obtain ⟨i,j,he⟩ := h.difference
  simp only [vectorOf,he,mul_sub,Finset.sum_sub_distrib,expand_eigenvalue]

theorem Joint.positive (h : F.Joint β) {w : Fin r → ℝ} (hw : 0 < β w) :
    0 < squareNorm β := by
  obtain ⟨i,hi⟩ : ∃ i, vectorOf β i ≠ 0 := by
    by_contra! hz
    rw [← h.evaluate w] at hw
    simp [hz] at hw
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem Joint.coroot_apply (h : F.Joint β) {w : Fin r → ℝ} (hw : 0 < β w) :
    β (corootOf β) = 2 := by
  rw [← h.evaluate]
  simp only [corootOf,mul_assoc,← Finset.mul_sum]
  exact div_mul_cancel₀ _ (h.positive hw).ne'

theorem Joint.eval_coroot (h : F.Joint β) (k : ℝ) (z : Fin r → ℝ) :
    parameter (k:ℂ) z (fun i ↦ (corootOf β i : ℂ)) =
      ((k * (2 / squareNorm β) * β z:ℝ):ℂ) := by
  rw [← h.evaluate z,Finset.mul_sum,Complex.ofReal_sum]
  unfold parameter
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (k : ℂ) * (z i:ℂ) * (corootOf β i : ℂ) = _
  unfold corootOf
  push_cast
  ring

#print axioms Joint.coroot_apply
#print axioms Joint.eval_coroot
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
