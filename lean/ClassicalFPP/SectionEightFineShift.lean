import ClassicalFPP.SectionEightFineCartan
import ClassicalFPP.SectionEightFineTraceComparison
import ClassicalFPP.SectionEightLeviCompactSum
import ClassicalFPP.SectionEightUnitaryRadical

/-! The shifted weight on the signed Levi and the radical half-sum in its oriented basis. -/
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
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.signedContent)
local notation "j₀" => Sites.fineAxis S
local notation "D₀" => Sites.fineEigen S
local notation "S₀" => Sites.fineSign S
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₀" => LieSubalgebra.inclusion Q.cartan_le_levi
namespace StarCoordinates
open PolarRestriction
local notation "M₁" => StarCoordinates.fineRealization C V S hg
local notation "a₁" => StarCoordinates.fineBasis C V S
local notation "e₁" => StarCoordinates.fineCompact C S
local notation "s₁" => (fun i ↦ side ((j₀) i))
variable (ξ : Module.Dual ℂ D.h)
local notation "W₁" => (fun i ↦ ξ ((e₁) i))

include hg in
theorem fine_radical_entry (i : Fin n) :
    C.basis.repr (2 • (Q.rhoU.comp V.includeCompact)) i = doubleRadical S.signedContent i := by
  rw [C.double_radical,hg]
  simp only [C.diagonalElement_apply,Complex.ofReal_re]

include hg in
theorem fine_compact_entry (i : Fin n) :
    C.basis.repr (2 • V.leviRhoCompact) i = S.fineCompactTrace i := by
  rw [C.levi_compact_rho V,equal_level_coefficient C.basis
    (fun j ↦ C.basis j V.compactGrading) i,hg]
  simp only [C.diagonalElement_apply,Complex.ofReal_inj,Finset.sum_filter,
    Sites.fineCompactTrace,compactEntry]

include hg in
theorem fine_lowest (he : ξ + 2 • V.leviRhoCompact =
    C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact)) (i : Fin n) :
    ξ ((e₁) i) = S.orientedLowest i := by
  have h := congrArg (fun v ↦ C.basis.repr v i) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,C.fine_compact_entry V S hg,
    C.fine_radical_entry V S hg,weight,realCoordinateWeightMap_coefficients] at h
  have h₁ := congrArg Complex.ofReal (S.orientation_mul i)
  push_cast at h h₁
  rw [C.fineCompact_repr,eq_sub_iff_add_eq.mpr h,Sites.orientedLowest,← S.signed_radical i,← h₁]
  ring

include hg in
theorem fine_radical_restore (i : Fin n) :
    ((a₁).dualBasis.repr Q.rhoU i).re = S.content i - S.fineCentre (S.content i) := by
  have h := C.fine_radical_entry V S hg i
  rw [two_smul,map_add,Finsupp.add_apply] at h
  rw [C.fineBasis_repr,Sites.fineCentre,sub_sub_cancel,← S.signed_radical i,← h]
  congr 1
  ring

end StarCoordinates

end ClassicalFPP.SectionEight
