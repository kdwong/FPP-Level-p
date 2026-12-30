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

namespace TypeBD
variable {n : ℕ} {odd : Bool}
local notation "J₀" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
local notation "s" => opposite (n := n) (odd := odd)
local notation "u" => entries (n := n) (odd := odd)

theorem diagonal_pair (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (hθ : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
      -M.φ X (s j) (s i)) :
    ∃ q : M.compactDiagonal P ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ X : M.compactDiagonal P, M.φ X.val.val = Matrix.diagonal (u (q X)) := by
  apply M.paired_coordinates P (s) opposite_twice (fun _ _ ↦ 1) (fun _ ↦ rfl)
    (by simpa only [one_mul] using hθ) (fun i ↦ Sum.inr (Sum.inl i))
  · intro x i
    rcases i with i|(i|i) <;> simp [entries,opposite]
  · exact fun _ _ ↦ rfl
  · intro v hv i
    rcases i with i|(i|i)
    · have h : v (.inl i) = -v (.inl i) := hv (.inl i)
      exact (mul_eq_zero.mp (show (2:ℂ) * v (.inl i) = 0 by
        rw [two_mul];exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num) |>.symm
    · rfl
    · exact (hv (.inr (.inl i))).symm

variable [P.pairCoordinates.Presentation]

/-- Compact weights and the Killing-form norm for a real
special linear form. -/
theorem compact_weights (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin n ⊕ Fin n))
    (hθ : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
      -M.φ X (s j) (s i))
    (hr : ∀ X : P.k, M.φ (σ X.val) = -(M.φ X.val)ᴴ)
    (hp : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) :
    ∃ (D : CompactWeightData P) (C : Matrices D n odd),
      D.HasKillingNorm ∧ C.phi = M.φ := by
  obtain ⟨q,hq⟩ := diagonal_pair P M hθ
  obtain ⟨D,hD,b,hb,hx⟩ := M.weights_of_coordinates P (u) hr hp hk q hq standardAxis
    (TypeBD.axes_injective axis_order axis_positive)
  have ho : StrictAnti fun i ↦ (b D.positiveElement i).re := by rw [hx]; exact axis_order
  have hd (i : Fin n) : 0 < (b D.positiveElement i).re := by rw [hx]; exact axis_positive _
  exact ⟨D,⟨M.φ,M.injective,M.units,hθ,b,hb,ho,fun i ↦ (hd i).le⟩,hD,rfl⟩
end TypeBD
end ClassicalFPP.SectionNine
