import AlgebraicFPP.StarLattice
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex

/-! The restriction of the Killing form to the diagonal under a signed permutation. -/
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
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "o₀" => opposite (n := n)
local notation "M" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))
local notation "E" i:arg => ((C.axes i).val.val : 𝔤)
local notation "B" => killingForm ℂ (𝔤)

open private Langlands.RealCoveringGroups.matrixLieReindex from
  LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex
open private Langlands.RealCoveringGroups.reindex_paired_mem_iff from
  LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex

/-- Permutations commuting with the pairing involution preserve the
restriction of the Killing form to the compact diagonal. -/
theorem killing_permute (e : Equiv.Perm (J)) (he : ∀ i, e (opposite i) = opposite (e i))
    (X Y X' Y' : D.h)
    (hx : ∀ i, diagonalEntries (C.coords X') (e i) = diagonalEntries (C.coords X) i)
    (hy : ∀ i, diagonalEntries (C.coords Y') (e i) = diagonalEntries (C.coords Y) i) :
    B X.val.val Y.val.val = B X'.val.val Y'.val.val := by
  have h : ∀ Z : Matrix (J) (J) ℂ, Matrix.reindex e e Z ∈ (M) ↔ Z ∈ (M) := by
    intro Z
    have hh := Langlands.RealCoveringGroups.reindex_paired_mem_iff e (o₀) opposite_twice Z
    have h₁ : e ∘ (o₀) ∘ e.symm = (o₀) := by
      funext i
      simp only [Function.comp_apply,he,Equiv.apply_symm_apply]
    rwa [h₁] at hh
  let f := Langlands.RealCoveringGroups.matrixLieReindex e (M) (M) h
  have hf (U V : D.h)
      (hu : ∀ i, diagonalEntries (C.coords V) (e i) = diagonalEntries (C.coords U) i) :
      f (C.phi U.val.val) = C.phi V.val.val := by
    apply Subtype.ext
    change Matrix.reindex e e (C.phi U.val.val).val = (C.phi V.val.val).val
    rw [C.diag,C.diag]
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp [Matrix.reindex_apply,diagonal_apply,hu]
  rw [← killingForm_of_equiv_apply C.phi X.val.val Y.val.val,
    ← killingForm_of_equiv_apply C.phi X'.val.val Y'.val.val,
    ← killingForm_of_equiv_apply f (C.phi X.val.val) (C.phi Y.val.val),
    hf X X' hx,hf Y Y' hy]

end StarCoordinates

end ClassicalFPP.SectionEight
