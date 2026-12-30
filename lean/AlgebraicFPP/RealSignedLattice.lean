import SharedGK.Modules.Basic
import AlgebraicFPP.CompactTorusLattice
import AlgebraicFPP.RealPositiveCoroots

/-! Integral dominant compact weights of the real special linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- In type D only the last entry may be negative. In type B all the
entries are nonnegative. Integrality uses the coordinate circles of the
orthogonal torus, including when the rank is one. -/
theorem signed_highest_weight (hD : D.HasKillingNorm)
    (T : CompactTorusMap D C.axes 1) {δ : CompactType A₀} {ν : Module.Dual ℂ D.h}
    (hν : D.IsHighestWeight δ ν) :
    ∃ z : Fin n → ℤ, (∀ i, ν (C.axes i) = (z i : ℂ)) ∧ Antitone z ∧
      (∀ i j, i < j → 0 ≤ z i + z j) ∧ (odd = true → ∀ i, 0 ≤ z i) := by
  obtain ⟨z,hz⟩ := T.integral hν
  simp only [one_mul] at hz
  refine ⟨z,hz,?_,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with he | hl
    · exact he ▸ le_rfl
    obtain ⟨α,hα,he⟩ := C.positive_difference hl
    obtain ⟨a,ha⟩ := hν.coroot_nat hD α hα
    rw [he,map_sub,hz,hz] at ha
    have heq : z i - z j = (a : ℤ) := by exact_mod_cast ha
    omega
  · intro i j hij
    obtain ⟨α,hα,he⟩ := C.positive_sum hij
    obtain ⟨a,ha⟩ := hν.coroot_nat hD α hα
    rw [he,map_add,hz,hz] at ha
    have heq : z i + z j = (a : ℤ) := by exact_mod_cast ha
    omega
  · intro ho i
    obtain ⟨α,hα,he⟩ := C.positive_short ho i
    obtain ⟨a,ha⟩ := hν.coroot_nat hD α hα
    rw [he,map_smul,smul_eq_mul,hz] at ha
    have heq : 2 * z i = (a : ℤ) := by exact_mod_cast ha
    omega

/-- Taking absolute values of the last coordinate preserves dominance. -/
theorem signed_partition {z : Fin n → ℤ} (hz : Antitone z)
    (hs : ∀ i j, i < j → 0 ≤ z i + z j) :
    Antitone fun i ↦ (z i).natAbs := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  have := hs i j hl
  have := hz hl.le
  dsimp only
  omega

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
