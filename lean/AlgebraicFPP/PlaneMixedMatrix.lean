import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMixedRotation
import ClassicalFPP.SectionSixRealCompactCartan
import AlgebraicFPP.OrthogonalCompactReality
import AlgebraicFPP.PlaneSignatureReal
import AlgebraicFPP.PlanePrefixDirection

/-! The signed infinitesimal rotations for the two rows of a mixed signature. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "g" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
local notation "d" => signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD
local notation "e" => Basis.ofEquivFun (d)
local notation "pair" => pairedPlane fit (signedAxes (e) o)

theorem paired_matrix (i : Fin r) :
    (mat) (D.h.incl (pair i)).val = Complex.I • (pairedRows fit o).circle i := by
  let t : Fin r ⊕ Fin b → ℝ := Sum.elim (Pi.single i (unitTurn (o.top.flip i)))
    (Pi.single (Fin.castLE fit i) (unitTurn (o.bottom.flip (Fin.castLE fit i))))
  have hu (a k : Fin r ⊕ Fin b) : (d) ((e) a) k = if a = k then 1 else 0 := by
    rw [← Basis.ofEquivFun_repr_apply,Basis.repr_self,Finsupp.single_apply]
  have he : (d) (pair i) = fun j ↦ (t j : ℂ) := by
    funext j
    simp only [pairedPlane,signedAxes,SpinTorus.orientedBasis_apply,
      apply_ite (d),map_add,map_neg,Pi.add_apply,Pi.neg_apply,ite_apply,hu]
    rcases j with j|j <;> simp [t,axisFlips,unitTurn,Pi.single_apply,apply_ite Complex.ofReal] <;> grind
  have h := signature_compact_real_coordinates_ambient (Fin 0) (Fin r) (Fin 1) (Fin b) P hθ D hD t
  rw [← he,LinearEquiv.symm_apply_apply] at h
  change (D.h.incl (pair i)).val = _ at h
  rw [h,signatureMatrices_tmul]
  exact congrArg (Complex.I • ·) (compact_turn fit o i)

#print axioms paired_matrix
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
