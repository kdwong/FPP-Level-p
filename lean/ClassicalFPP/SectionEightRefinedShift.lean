import ClassicalFPP.SectionEightRefinedGradeSign
import ClassicalFPP.SectionEightFineShift

/-! The radical and compact half-sums on a component of the refined Levi. -/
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
  (C : StarCoordinates D n)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (a : ℝ)
  (hg : V.compactGrading = C.diagonalElement (S.componentGrade a))
namespace StarCoordinates
open PolarRestriction

include hg

theorem refined_radical_entry (i : Fin n) (hi : |S.unitaryGrade i| = a) :
    C.basis.repr (2 • (Q.rhoU.comp V.includeCompact)) i = doubleRadical S.signedContent i := by
  rw [C.double_radical,hg]
  simp only [C.diagonalElement_apply,Complex.ofReal_re]
  exact S.component_radical a i hi

theorem refined_compact_entry (i : Fin n) (hi : |S.unitaryGrade i| = a) :
    C.basis.repr (2 • V.leviRhoCompact) i = S.fineCompactTrace i := by
  have he (j : Fin n) : S.componentGrade a j = S.componentGrade a i ↔
      S.signedContent j = S.signedContent i :=
    eq_comm.trans ((S.component_grade_eq a i j hi).trans eq_comm)
  rw [C.levi_compact_rho V,equal_level_coefficient C.basis
    (fun j ↦ C.basis j V.compactGrading) i,hg]
  simp only [C.diagonalElement_apply,Complex.ofReal_inj,Finset.sum_filter,
    Sites.fineCompactTrace,compactEntry,he]

/-- The compact lowest weight on the selected axes is unchanged by
the coarsening on the other components. -/
theorem refined_lowest (ξ : Module.Dual ℂ D.h)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (i : Fin n) (hi : |S.unitaryGrade i| = a) :
    ξ (C.fineCompact S i) = S.orientedLowest i := by
  have h := congrArg (fun v ↦ C.basis.repr v i) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,
    C.refined_compact_entry V S a hg i hi,C.refined_radical_entry V S a hg i hi,
    weight,realCoordinateWeightMap_coefficients] at h
  have h₁ := congrArg Complex.ofReal (S.orientation_mul i)
  push_cast at h h₁
  rw [C.fineCompact_repr,eq_sub_iff_add_eq.mpr h,Sites.orientedLowest,← S.signed_radical i,← h₁]
  ring

end StarCoordinates

end ClassicalFPP.SectionEight
