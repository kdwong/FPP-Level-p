import ClassicalFPP.SectionFiveExchangeFibreParity
import ClassicalFPP.SectionFiveQuaternionicCompactBlocks
import ClassicalFPP.SymplecticReindex
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Logic.Equiv.Sum

/-! The actual two-plane symplectic Levi for arbitrary chosen line indices. -/

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
universe u

/-- Relabelling symplectic coordinates uses the existing skew-adjoint
restriction of the matrix algebra equivalence. -/
def symplecticCoordinateLieEquiv {I J : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : I ≃ J) :
    LieAlgebra.Symplectic.sp I ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp J ℂ :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose (Matrix.J I ℂ)
    (symplecticCoordinateReindex (S := ℂ) e) (fun _ ↦ rfl)).trans
    (LieEquiv.ofEq
      (skewAdjointMatricesLieSubalgebra
        (symplecticCoordinateReindex (S := ℂ) e (Matrix.J I ℂ)))
      (LieAlgebra.Symplectic.sp J ℂ)
      (by rw [symplecticCoordinateReindex_J]; rfl))

theorem symplecticCoordinateLieEquiv_val {I J : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (X : LieAlgebra.Symplectic.sp I ℂ) :
    (symplecticCoordinateLieEquiv e X).val = symplecticCoordinateReindex e X.val := rfl

theorem symplecticCoordinateLieEquiv_diagonal {I J : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : I ≃ J) (a : I → ℂ) :
    symplecticCoordinateLieEquiv e (minusculeDiagonal a).val =
      (minusculeDiagonal (fun j ↦ a (e.symm j))).val := by
  apply Subtype.ext
  rw [symplecticCoordinateLieEquiv_val]
  ext (i | i) (j | j) <;>
    simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
      minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      Matrix.fromBlocks, Matrix.diagonal]

variable {s : ℕ} (e : Fin 2 ↪ Fin s)

/-- The complementary prescribed line indices. No ordering or cardinality
choice is imposed on the complement. -/
abbrev ExchangePlaneComplement := {j : Fin s // j ∉ Set.range e}

/-- The chosen pair and its actual complement exhaust the original indices. -/
def exchangePlaneIndexEquiv : Fin 2 ⊕ ExchangePlaneComplement e ≃ Fin s :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl (ExchangePlaneComplement e))).trans
    (Equiv.sumCompl (fun j : Fin s ↦ j ∈ Set.range e))

theorem exchangePlaneIndexEquiv_left (i : Fin 2) :
    exchangePlaneIndexEquiv e (.inl i) = e i := by
  simp [exchangePlaneIndexEquiv, Equiv.sumCompl_apply_inl]

theorem exchangePlaneIndexEquiv_right (j : ExchangePlaneComplement e) :
    exchangePlaneIndexEquiv e (.inr j) = j.val := by
  simp [exchangePlaneIndexEquiv, Equiv.sumCompl_apply_inr]

/-- The actual Sp(2) and complementary symplectic Lie algebra inside the
original compact matrix algebra, for an arbitrary chosen pair of planes. -/
def exchangePlaneLeviLieHom :
    (exchangeLie × LieAlgebra.Symplectic.sp (ExchangePlaneComplement e) ℂ) →ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp (Fin s) ℂ :=
  (symplecticCoordinateLieEquiv (exchangePlaneIndexEquiv e)).toLieHom.comp
    (quaternionicCompactBlockLieHom (Fin 2) (ExchangePlaneComplement e))

theorem exchangePlaneLeviLieHom_injective : Function.Injective (exchangePlaneLeviLieHom e) :=
  (symplecticCoordinateLieEquiv (exchangePlaneIndexEquiv e)).injective.comp
    (quaternionicCompactBlockLieHom_injective (Fin 2) (ExchangePlaneComplement e))

private theorem compactBlockLieHom_diagonal {I J : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (a : I → ℂ) (b : J → ℂ) :
    quaternionicCompactBlockLieHom I J ((minusculeDiagonal a).val, (minusculeDiagonal b).val) =
      (minusculeDiagonal (Sum.elim a b)).val := by
  apply Subtype.ext
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, minusculeDiagonal,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      Matrix.fromBlocks, Matrix.diagonal]

/-- The Cartan coordinates in the actual Levi are exactly the prescribed
two coordinates and the unchanged complementary coordinates. -/
theorem exchangePlaneLeviLieHom_diagonal (a : Fin 2 → ℂ) (b : ExchangePlaneComplement e → ℂ) :
    exchangePlaneLeviLieHom e ((minusculeDiagonal a).val, (minusculeDiagonal b).val) =
      (minusculeDiagonal (fun j ↦ Sum.elim a b ((exchangePlaneIndexEquiv e).symm j))).val := by
  change symplecticCoordinateLieEquiv (exchangePlaneIndexEquiv e)
    (quaternionicCompactBlockLieHom (Fin 2) (ExchangePlaneComplement e)
      ((minusculeDiagonal a).val, (minusculeDiagonal b).val)) = _
  rw [compactBlockLieHom_diagonal, symplecticCoordinateLieEquiv_diagonal]

end ClassicalFPP.SectionFive
