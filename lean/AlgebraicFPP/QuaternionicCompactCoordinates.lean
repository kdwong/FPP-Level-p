import SharedGK.Modules.Basic
import AlgebraicFPP.PairedRegularParameter
import AlgebraicFPP.LinearPairedCoordinates

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g

namespace TypeC
variable {n : ℕ}
local notation "J₀" => Fin n ⊕ Fin n
local notation "s" => SectionEight.opposite (n := n)
local notation "u" => SectionEight.diagonalEntries (n := n)

theorem diagonal_pair (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n))
    (hθ : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
      -(sign i * sign j * M.φ X (s j) (s i))) :
    ∃ q : M.compactDiagonal P ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ X : M.compactDiagonal P, M.φ X.val.val = Matrix.diagonal (u (q X)) := by
  apply M.paired_coordinates P (s) SectionEight.opposite_twice (fun i j ↦ sign i * sign j) sign_sq hθ (Sum.inl)
  · intro x i
    rcases i with i|i <;> simp [SectionEight.diagonalEntries,SectionEight.opposite]
  · exact fun _ _ ↦ rfl
  · intro v hv i
    rcases i with i|i
    · rfl
    · exact (hv (.inl i)).symm

variable [P.pairCoordinates.Presentation]

/-- Compact weights and the Killing-form norm for a quaternionic
special linear form. -/
theorem compact_weights (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n))
    (hθ : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
      -(sign i * sign j * M.φ X (s j) (s i)))
    (hr : ∀ X : P.k, M.φ (σ X.val) = -(M.φ X.val)ᴴ)
    (hp : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) :
    ∃ (D : CompactWeightData P) (C : Matrices D n),
      D.HasKillingNorm ∧ C.phi = M.φ := by
  obtain ⟨q,hq⟩ := diagonal_pair P M hθ
  obtain ⟨D,hD,b,hb,hx⟩ := M.weights_of_coordinates P (u) hr hp hk q hq standardAxis
    (SectionNine.axes_injective axis_order axis_positive)
  have ho : StrictAnti fun i ↦ (b D.positiveElement i).re := by rw [hx]; exact axis_order
  have hd (i : Fin n) : 0 < (b D.positiveElement i).re := by rw [hx]; exact axis_positive _
  exact ⟨D,⟨M.φ,M.injective,M.units,hθ,b,hb,ho,hd⟩,hD,rfl⟩
end TypeC
end ClassicalFPP.SectionNine
