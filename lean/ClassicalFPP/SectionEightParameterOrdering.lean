import ClassicalFPP.SectionEightParameterReflections
import Mathlib.Data.Fin.Tuple.Sort

/-! The closed dominant chamber for the real plane parameters. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates
variable (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1) (t : ℂ)
local notation "I" => Fin (r+1)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "d" k:arg => unpairedSlot hd k
local notation "μ₀" y:arg => T.ordinaryParameter hd t y
local notation "π₀" => T.ordinaryCartan
local notation "J₀" => I ⊕ (I ⊕ Fin δ)
local notation "χ" y:arg => T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t y)

include hδ in
theorem parameter_absolute (y : I → ℝ) : χ y = χ (fun j ↦ |y j|) := by
  let u (S : Finset (I)) (j : I) := if j ∈ S then |y j| else y j
  have h (S : Finset (I)) : χ y = χ (u S) := by
    induction S using Finset.induction_on with
    | empty => simpa [u]
    | @insert i S hi ih =>
      by_cases hy : 0 ≤ y i
      · have he : u (insert i S) = u S := by
          funext j
          by_cases hj : j = i <;> simp [u,hj,hi,abs_of_nonneg hy]
        rw [he]
        exact ih
      have he : u (insert i S) = fun j ↦ if j = i then -u S j else u S j := by
        funext j
        by_cases hj : j = i <;> simp [u,hj,hi,abs_of_neg (lt_of_not_ge hy)]
      rw [he]
      exact ih.trans (T.parameter_reflection hd hδ t i (u S))
  simpa [u] using h Finset.univ

include hδ in
theorem ordered_parameter (y : I → ℝ) :
    ∃ w : I → ℝ, Antitone w ∧ (∀ i, 0 ≤ w i) ∧ χ y = χ w := by
  let z (i : I) := |y i|
  let σ := Tuple.sort (α := OrderDual ℝ) z
  exact ⟨z ∘ σ,Tuple.monotone_sort (α := OrderDual ℝ) z,fun i ↦ abs_nonneg _,
    (T.parameter_absolute hd hδ t y).trans (T.parameter_permutation hd hδ t σ z)⟩

end ClassicalFPP.SectionEight.DiagonalChamber
