import ClassicalFPP.SectionEightCompactAxisIntegral
import ClassicalFPP.SectionSevenCompactParity
import AlgebraicFPP.Coordinates

/-! The parity of all compact highest weights is forced by the determinant line. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
open ABPTV RationalComodule Langlands.HarishChandra CategoryTheory
variable [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair}
  {μ : CompactType A} {t : ℤ}
local notation "Y" => inCoordinates R X

/-- All compact highest weights in a simple module containing the
determinant type of exponent $t/2$ have the same parity on every
axis. In particular the parity is automatic for the connected cover. -/
theorem determinant_parity (hD : D.HasKillingNorm)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    {τ : CompactType A} {ν : Module.Dual ℂ D.h} (hτ : τ.Occurs (Y).coaction)
    (hν : D.IsHighestWeight τ ν) :
    ∃ m : Fin n → ℤ, Antitone m ∧ (∀ i, m i % 2 = t % 2) ∧ ν = C.weight m := by
  have hi := (inCoordinates_simple R X).mp hX
  choose k hk using fun i ↦ SectionSeven.occurring_highest_coset R.separates hK hi
    ho hw hτ hν (C.axes i) 1 (C.compact_axis_integral i)
  let m (i : Fin n) := t + 2 * k i
  have he : ν = C.weight m := by
    apply C.axes.ext
    intro i
    rw [hk,C.weight_axes,C.weight_axes]
    unfold m
    push_cast
    ring
  refine ⟨m,?_,fun i ↦ by unfold m; omega,he⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨α,hα,hc⟩ := C.coroot_axes h
  obtain ⟨a,ha⟩ := hν.coroot_nat hD α hα
  rw [hc,map_sub,he,C.weight_axes,C.weight_axes] at ha
  have hh : (m i : ℂ) - m j = 2*(a:ℂ) := by linear_combination 2 * ha
  have ha' : m i - m j = 2*(a:ℤ) := by exact_mod_cast hh
  omega

end StarCoordinates

end ClassicalFPP.SectionEight
