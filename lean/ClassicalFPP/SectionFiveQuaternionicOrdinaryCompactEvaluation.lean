import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactCentralizer
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompact
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation

/-! Points of the actual compact centralizer from the prescribed symplectic product. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "hε" => signaturePlaneSign_square (Fin (s + m)) (Fin s)
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "I" => quaternionicLieCentralizerHopfIdeal (s + m) s H

private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance

variable (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)

private def compactProductEval : A →ₐ[ℂ] ℂ :=
  quaternionicCompactProductComplexEval (s + m) s
    (quaternionicOrdinaryCompactProductHom s m ℂ g).1
    (quaternionicOrdinaryCompactProductHom s m ℂ g).2

private theorem compactProductEval_matrix :
    (quaternionicCompactProductMatrix (s + m) s).map (compactProductEval s m g) =
      quaternionicOrdinaryCompactProductMatrix s m ℂ g := by
  apply (quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) ℂ).injective
  exact (quaternionicCompactProductComplexEval_blocks (s + m) s _ _).trans
    ((quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) ℂ).apply_symm_apply _).symm

private theorem compactProductEval_kernel :
    (I).toIdeal ≤ RingHom.ker (compactProductEval s m g).toRingHom := by
  rw [quaternionicLieCentralizerHopfIdeal_toIdeal]
  apply (matrixCentralizerIdeal_le_ker_iff _ _ _).mpr
  have hH : ((quaternionicSymplecticComplexification ε hε) H).val =
      (quaternionicResidualSplitElement s m d).val.val := by
    change (quaternionicSymplecticComplexificationMap ε H).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul]
    simp
  change Commute
    ((quaternionicCompactProductMatrix (s + m) s).map (compactProductEval s m g))
    ((((quaternionicSymplecticComplexification ε hε) H).val).map (algebraMap ℂ ℂ))
  rw [hH, compactProductEval_matrix]
  exact quaternionicOrdinaryCompactProductMatrix_commutes_split s m g d

/-- The prescribed product determines a point of the full original
compact split-element centralizer. -/
def quaternionicOrdinaryCompactProductEval : B →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (I).toIdeal (compactProductEval s m g)
    (compactProductEval_kernel s m d g)

/-- Evaluation on the actual centralizer has the prescribed original
defining matrix. -/
theorem quaternionicOrdinaryCompactProductEval_matrix :
    (quaternionicCompactProductMatrix (s + m) s).map
      ((quaternionicOrdinaryCompactProductEval s m d g).comp
        (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom) =
      quaternionicOrdinaryCompactProductMatrix s m ℂ g :=
  compactProductEval_matrix s m g

end ClassicalFPP.SectionFive
