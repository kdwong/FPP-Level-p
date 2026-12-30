import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45PlaneFibre
/-! Transport of the crossed operator on compact multiplicity spaces. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

theorem plane_motion_difference {r : ℕ}
    (d c x y : Fin r → ℝ) (t u : ℝ)
    (hx : ∀ i, x i = c i + t * d i) (hy : ∀ i, y i = c i + u * d i)
    (p q : Fin r ⊕ Fin r)
    (he : OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p = OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q - OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q - OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
  have shift (z : Fin r → ℝ) (a : ℝ) (hz : ∀ i, z i = c i + a * d i)
      (k : Fin r ⊕ Fin r) : w z k = w c k + a * w d k := by
    cases k with
    | inl k => exact hz k
    | inr k => change -z k = -c k + a * (-d k); rw [hz]; ring
  change w d p = w d q at he
  change w x q - w x p = w y q - w y p
  rw [shift x t hx, shift x t hx, shift y u hy, shift y u hy, he]
  ring

open scoped MovingSignInstances

set_option maxHeartbeats 850000 in
theorem plane_fixed_compact_maps {n : ℕ}
    (κ : CompactType (compactSymplecticCoordinateAlgebra n))
    {X₀ X₁ A₀ A₁ Y₀ Y₁ : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (i₀ : X₀ ⟶ A₀) (i : X₁ ⟶ A₁) (b₀ : A₀ ⟶ Y₀) (b : A₁ ⟶ Y₁)
    (e : X₀.V ≃ₗ[ℂ] X₁.V) (j : A₁.V → A₀.V) (f : Y₁.V ≃ₗ[ℂ] Y₀.V)
    (he : e.toLinearMap.rTensor (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) ∘ₗ X₀.coact =
      X₁.coact ∘ₗ e.toLinearMap)
    (hf : f.toLinearMap.rTensor (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) ∘ₗ Y₁.coact =
      Y₀.coact ∘ₗ f.toLinearMap)
    (hi : ∀ x, j (Representations.linearMap i (e x)) = Representations.linearMap i₀ x)
    (hb : ∀ y, Representations.linearMap b₀ (j y) = f (Representations.linearMap b y)) :
    (signMultiplicityEquiv κ (X := Y₁) (Z := Y₀) f hf).toLinearMap.comp
      (signMultiplicityMap κ (i ≫ b)) =
    (signMultiplicityMap κ (i₀ ≫ b₀)).comp
      (signMultiplicityEquiv κ (X := X₀) (Z := X₁) e he).symm.toLinearMap := by
  apply LinearMap.ext
  intro t
  apply DFunLike.ext
  intro u
  have hinc := (congrArg (fun z ↦ j (Representations.linearMap i z))
    (e.apply_symm_apply (t u)).symm).trans (hi (e.symm (t u)))
  exact (hb (Representations.linearMap i (t u))).symm.trans
    (congrArg (Representations.linearMap b₀) hinc)

end ClassicalFPP.SectionFour
