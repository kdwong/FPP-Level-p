import AlgebraicFPP.Symplectic.FibreCartan
import AlgebraicFPP.MatrixFactorRestriction

/-! Infinitesimal characters on the eigenspaces of a diagonal grading. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction.Fibre.Realization
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {x : ℝ}
  {n : ℕ} (D : Realization Q.l w) (e : Fin n ≃ {i // w i = x})

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
variable (b : Basis I ℂ Q.C.h) (hb : ∀ i, D.matrix (LieSubalgebra.inclusion Q.cartan_le_levi (b i)) = single i i 1)

include hb in
theorem diagonal_of_axes (H : Q.C.h) : (D.matrix ((j) H)).IsDiag := by
  intro i k hik
  rw [← b.sum_repr H,map_sum,map_sum,Matrix.sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [map_smul,map_smul,hb,Matrix.smul_apply]
  by_cases hit : i = t
  · subst t
    simp [hik.symm,hik]
  · simp [Matrix.single_apply,Ne.symm hit]

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

include hb in
theorem parameter_restriction (Z : Representations.{0} Q.leviPair)
    (η : Module.Dual ℂ Q.C.h) (hz : Q.HasLeviInfinitesimalCharacter Z η) :
    HasInfinitesimalCharacter (Z.action.comp (D.inclusion e))
      (matrixShiftedCartanCharacter n (lowerCartanProjection n)
        (fun i ↦ b.dualBasis.repr η (e i).val)) := by
  let hd := D.diagonal_of_axes (Q := Q) b hb
  have h := SectionFour.matrixFactor_character Q n (D.product e)
    (D.diagonal (Q := Q) e hd) (D.diagonal_square (Q := Q) e hd) Z η hz
  have hi : (D.product e).toLieHom.comp
      (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) (D.project e).ker) = D.inclusion e := by
    apply LieHom.ext
    exact D.product_zero e
  rwa [hi,funext (D.parameter (Q := Q) e hd b hb η)] at h

end ClassicalFPP.PolarRestriction.Fibre.Realization
