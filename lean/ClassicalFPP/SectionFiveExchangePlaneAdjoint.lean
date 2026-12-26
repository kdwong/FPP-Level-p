import ClassicalFPP.SectionFiveExchangeComplementWeightSpace
import ClassicalFPP.SectionFiveCompactSymplecticRealForm

/-! The actual paired symplectic embedding is closed under adjoints. -/

noncomputable section
open LieAlgebra Matrix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
universe u

/-- Coordinate relabelling preserves the original matrix adjoint. -/
theorem symplecticCoordinateLieEquiv_adjoint
    {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (X : LieAlgebra.Symplectic.sp I ℂ) :
    compactSymplecticAdjoint (symplecticCoordinateLieEquiv e X) =
      symplecticCoordinateLieEquiv e (compactSymplecticAdjoint X) := by
  apply Subtype.ext
  rfl

/-- The existing symplectic block embedding preserves adjoints in both factors. -/
theorem quaternionicCompactBlockLieHom_adjoint
    (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (X : LieAlgebra.Symplectic.sp I ℂ) (Y : LieAlgebra.Symplectic.sp J ℂ) :
    compactSymplecticAdjoint (quaternionicCompactBlockLieHom I J (X, Y)) =
      quaternionicCompactBlockLieHom I J
        (compactSymplecticAdjoint X, compactSymplecticAdjoint Y) := by
  apply Subtype.ext
  let E := quaternionicCompactBlockCoordinates I J
  have hc (Z : Matrix ((I ⊕ I) ⊕ (J ⊕ J)) ((I ⊕ I) ⊕ (J ⊕ J)) ℂ) :
      (E.symm Z).conjTranspose = E.symm Z.conjTranspose := rfl
  change (E.symm (Matrix.fromBlocks X.val 0 0 Y.val)).conjTranspose =
    E.symm (Matrix.fromBlocks X.val.conjTranspose 0 0 Y.val.conjTranspose)
  simp only [hc, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

/-- The selected two-plane embedding preserves adjoints, with its
unchanged complementary symplectic factor retained. -/
theorem exchangePlaneLeviLieHom_adjoint {s : ℕ} (e : Fin 2 ↪ Fin s)
    (X : exchangeLie) (Y : LieAlgebra.Symplectic.sp (ExchangePlaneComplement e) ℂ) :
    compactSymplecticAdjoint (exchangePlaneLeviLieHom e (X, Y)) =
      exchangePlaneLeviLieHom e (compactSymplecticAdjoint X, compactSymplecticAdjoint Y) := by
  change compactSymplecticAdjoint (symplecticCoordinateLieEquiv (exchangePlaneIndexEquiv e)
    (quaternionicCompactBlockLieHom (Fin 2) (ExchangePlaneComplement e) (X, Y))) = _
  rw [symplecticCoordinateLieEquiv_adjoint, quaternionicCompactBlockLieHom_adjoint]
  rfl

/-- The actual diagonal local symplectic algebra is closed under the
componentwise matrix adjoint of the original compact product. -/
theorem exchangePlanePairedLieHom_adjoint {p q : ℕ}
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (X : exchangeLie) :
    (compactSymplecticAdjoint (exchangePlanePairedLieHom e f X).1,
      compactSymplecticAdjoint (exchangePlanePairedLieHom e f X).2) =
        exchangePlanePairedLieHom e f (compactSymplecticAdjoint X) := by
  apply Prod.ext
  · exact (exchangePlaneLeviLieHom_adjoint e X 0).trans
      (congrArg (fun Y ↦ exchangePlaneLeviLieHom e (compactSymplecticAdjoint X, Y))
        (Subtype.ext Matrix.conjTranspose_zero))
  · exact (exchangePlaneLeviLieHom_adjoint f X 0).trans
      (congrArg (fun Y ↦ exchangePlaneLeviLieHom f (compactSymplecticAdjoint X, Y))
        (Subtype.ext Matrix.conjTranspose_zero))

end ClassicalFPP.SectionFive
