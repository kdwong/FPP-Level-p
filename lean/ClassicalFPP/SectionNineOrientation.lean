import ClassicalFPP.SectionNineReflectedRows
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.CompactHighestGrading

/-! Separation of the two orientations by evaluation on the Cartan
element whose coordinates are all one. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open Rows
variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) {n : ℕ}


/-- The evaluations of all negative roots of type D are nonpositive
on the specified element. -/
theorem nonpositive_D (e : Fin (n+1) → Module.Dual ℂ D.h) (H : D.h)
    (hH : ∀ a, e a H = 1)
    (negativeRoots : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 →
      ∃ i j, i < j ∧ (α.1.toLinear = e j - e i ∨ α.1.toLinear = -(e i + e j))) :
    ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 H).re ≤ 0 := by
  intro α hα
  obtain ⟨a,b,_,he⟩ := negativeRoots α hα
  change ((α.1.toLinear : Module.Dual ℂ D.h) H).re ≤ 0
  rcases he with h|h <;> rw [h] <;> simp [hH]

def rowWeight (e : Fin (n+1) → Module.Dual ℂ D.h) (x : Fin (n+1) → ℤ) :
    Module.Dual ℂ D.h := ∑ i, (x i : ℂ) • e i

theorem negative_total (e : Fin (n+1) → Module.Dual ℂ D.h) (H : D.h)
    (hH : ∀ a, e a H = 1) (κ : Fin (n+1) → ℕ) :
    (rowWeight (D := D) e (negative κ) H).re =
      (↑(∑ a, κ a) : ℝ) - 2 * κ (Fin.last n) := by
  have he (a) : (negative κ a : ℂ) =
      (κ a : ℂ) - if a = Fin.last n then (2 : ℂ) * κ (Fin.last n) else 0 := by
    by_cases ha : a = Fin.last n
    · subst a
      simp only [negative, if_true, Int.cast_neg, Int.cast_natCast]
      ring
    simp [negative,ha]
  simp only [rowWeight, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hH, mul_one, he, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [Complex.re_sum]

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- The sum of the coordinates on a lowest type with the opposite
orientation is strictly smaller than every sum allowed by the positive series. -/
theorem excludes_negative (e : Fin (n+1) → Module.Dual ℂ D.h) (H : D.h)
    (hH : ∀ a, e a H = 1)
    (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 H).re ≤ 0)
    {ℓ κ : Fin (n+1) → ℕ} (hsize : ∑ a, κ a = ∑ a, ℓ a)
    (hκ : 0 < κ (Fin.last n))
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ (rowWeight (D := D) e (negative κ)))
    (b : Fin (n+1) → ℕ) :
    let T := P.compactTypePairLift C.ambientPoints δ
    (T.action (H : P.k)).eigenspace (∑ a, ((ℓ a : ℂ) + 2 * b a)) = ⊥ := by
  obtain ⟨v,hv,hcart,hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ _ hδ
  have hm := C.compactType_weightEvaluation_of_highestWeight (P.compactTypePairLift C.ambientPoints δ)
    (P.compactTypePairLift_irreducible C.ambientPoints δ) H hneg _ v hv hcart hpos
  refine hm.2.2 _ ?_
  rw [negative_total (D := D) e H hH, hsize]
  have hlt : (0 : ℝ) < 2 * (κ (Fin.last n) : ℝ) := by positivity
  apply lt_of_lt_of_le (sub_lt_self _ hlt)
  simp only [Complex.re_sum, Complex.add_re, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro a _
  simp

end ClassicalFPP.SectionNine
