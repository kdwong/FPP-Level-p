import SharedGK.Modules.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Complex.Basic

/-! General-linear matrix parameters over a fixed complex algebra. -/

noncomputable section
open TauCeti.GeneralLinear Matrix

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable (A : CommAlgCat ℂ) (n : ℕ)

/-- Adjoin an invertible matrix to a complex algebra, retaining the
specified complex scalar structure on its coefficients. -/
def generalLinearParameterAlgebra : CommAlgCat ℂ := by
  letI : Algebra ℂ (coordinateHopfAlgebra A n) :=
    ((algebraMap A (coordinateHopfAlgebra A n)).comp (algebraMap ℂ A)).toAlgebra
  exact CommAlgCat.of ℂ (coordinateHopfAlgebra A n)

def generalLinearParameterConstants : A →ₐ[ℂ] generalLinearParameterAlgebra A n where
  toRingHom := algebraMap A (coordinateHopfAlgebra A n)
  commutes' _ := rfl

def generalLinearParameterMatrix : Matrix.GeneralLinearGroup (Fin n)
    (generalLinearParameterAlgebra A n) :=
  Matrix.GeneralLinearGroup.mk'' (genericMatrix A n) (isUnit_det_genericMatrix A n)

/-- An integral coefficient algebra remains integral after adjoining
the entries and inverse determinant of an arbitrary square matrix. -/
theorem generalLinearParameterAlgebra_isDomain [IsDomain A] :
    IsDomain (generalLinearParameterAlgebra A n) := by
  letI : IsDomain (CoordinateRing A n) :=
    Localization.Away.isDomain (Matrix.det_mvPolynomialX_ne_zero (Fin n) A)
  exact (coordinateHopfAlgebraAlgEquiv A n).symm.toRingEquiv.isDomain

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- Specialization of the coefficient algebra and the independent
general-linear matrix. -/
def generalLinearParameterEval (f : A →ₐ[ℂ] S) (g : Matrix.GeneralLinearGroup (Fin n) S) :
    generalLinearParameterAlgebra A n →ₐ[ℂ] S := by
  letI : Algebra A S := f.toRingHom.toAlgebra
  let F := (generalLinearToPoint (R := A) n g).ofConv
  refine { toRingHom := F.toRingHom, commutes' := ?_ }
  intro z
  change F (algebraMap A (coordinateHopfAlgebra A n) (algebraMap ℂ A z)) = algebraMap ℂ S z
  exact (F.commutes (algebraMap ℂ A z)).trans (f.commutes z)

theorem generalLinearParameterEval_constants (f : A →ₐ[ℂ] S)
    (g : Matrix.GeneralLinearGroup (Fin n) S) :
    (generalLinearParameterEval A n f g).comp (generalLinearParameterConstants A n) = f := by
  letI : Algebra A S := f.toRingHom.toAlgebra
  apply AlgHom.ext
  intro a
  exact ((generalLinearToPoint (R := A) n g).ofConv.commutes a)

theorem generalLinearParameterEval_matrix (f : A →ₐ[ℂ] S)
    (g : Matrix.GeneralLinearGroup (Fin n) S) :
    (generalLinearParameterMatrix A n).val.map (generalLinearParameterEval A n f g) = g.val := by
  letI : Algebra A S := f.toRingHom.toAlgebra
  ext i j
  change (generalLinearToPoint (R := A) n g).ofConv (genericMatrix A n i j) = g.val i j
  simpa only [genericMatrix_apply] using generalLinearToPoint_apply (R := A) n g i j

end ClassicalFPP
