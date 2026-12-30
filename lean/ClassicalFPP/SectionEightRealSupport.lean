import ClassicalFPP.SectionEightDiagonalRoots
import ClassicalFPP.PairedRealSupport

/-! Every paired collection of coordinate axes is defined over the given real form. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice

namespace StarCoordinates

theorem diagonal_axis (i : Fin n) :
    C.phi (C.diagonalElement (Pi.single i 1)).val.val = R (.inl i) (.inl i) := by
  apply Subtype.ext
  rw [C.diag,orthogonalPairingRootVector_eq_diagonal,diagonalElement,
    C.coords.apply_symm_apply]
  congr 1
  funext j
  rcases j with j|j <;>
    simp [opposite,diagonalEntries,Pi.single_apply,apply_ite (Complex.ofReal)]

include hD in
theorem axis_imaginary (i : J) :
    σ (C.phi.symm (R i i)) = -C.phi.symm (R i i) := by
  have h (a : Fin n) : σ (C.phi.symm (R (.inl a) (.inl a))) =
      -C.phi.symm (R (.inl a) (.inl a)) := by
    rw [← C.diagonal_axis a,C.phi.symm_apply_apply]
    obtain ⟨Y,hY⟩ := (C.chamber C.order).imaginary hD (Pi.single a 1)
    change (C.diagonalElement (Pi.single a 1)).val.val =
      Complex.I ⊗ₜ[ℝ] Y.val at hY
    rw [hY,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
  rcases i with i|i
  · exact h i
  have he : R (.inr i) (.inr i) = -R (.inl i) (.inl i) :=
    orthogonalPairingRootVector_opp_eq_neg _ opposite_twice (Sum.inl i) (Sum.inl i)
  rw [he,map_neg,map_neg,h]

include hD in
theorem real_support {s : Set (J)} (hs : ∀ i, opposite i ∈ s ↔ i ∈ s)
    (X : 𝔤) (hX : Supported s (C.phi X).val) :
    Supported s (C.phi (σ X)).val :=
  paired_real _ opposite_twice C.phi hs
    (by rintro (i|i) _ <;> simp [opposite]) (fun i _ ↦ C.axis_imaginary hD i) X hX

end StarCoordinates

end ClassicalFPP.SectionEight
