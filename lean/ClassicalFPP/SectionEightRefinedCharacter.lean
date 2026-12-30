import ClassicalFPP.SectionEightRefinedShift
import ClassicalFPP.SectionEightComponentLabels
import AlgebraicFPP.UnitaryInducingCharacter

/-! The labelled infinitesimal character of an intermediate component. -/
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
variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'} (U : BottomLayerCartan D Q')
  (hf : U.compactGrading = C.diagonalElement S.signedContent)
  (φ : Module.Dual ℂ Q'.C.h) (ψ : Module.Dual ℂ Q.C.h)
  (he : (φ + Q'.rhoU).comp U.includeCompact = (ψ + Q.rhoU).comp V.includeCompact)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "idx" => Sites.componentIndex S a
include hg hf he

/-- Equality after the two radical shifts implies equality before
the shifts on each axis of the distinguished component. -/
theorem refined_parameter (i : Fin n) (hi : |S.unitaryGrade i| = a) :
    (C.fineBasis U S).dualBasis.repr φ i = (C.fineBasis V S).dualBasis.repr ψ i := by
  have hr := (C.fine_radical_entry U S hf i).trans (C.refined_radical_entry V S a hg i hi).symm
  have hh : C.basis.repr (Q'.rhoU.comp U.includeCompact) i =
      C.basis.repr (Q.rhoU.comp V.includeCompact) i := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [two_mul,two_mul]
    simpa only [two_smul,map_add,Finsupp.add_apply] using hr
  have h : φ.comp U.includeCompact + Q'.rhoU.comp U.includeCompact =
      ψ.comp V.includeCompact + Q.rhoU.comp V.includeCompact := he
  have hv := congrArg (fun v ↦ C.basis.repr v i) h
  simp only [map_add,Finsupp.add_apply,hh,add_left_inj] at hv
  rw [C.fineBasis_repr,C.fineBasis_repr,hv]

/-- The labelled inducing character, with its ordering within the
individual blocks, survives passage through the intermediate Levi. -/
theorem refined_inducing (ha : 0 < a) (u : ℝ) (B : UnitaryBlockDatum p₀ q₀)
    (h : B.InducingCharacter u (fun j ↦ (C.fineBasis U S).dualBasis.repr φ ((idx) j))) :
    B.InducingCharacter u (fun j ↦ (C.fineBasis V S).dualBasis.repr ψ ((idx) j)) := by
  obtain ⟨e,hm,hs⟩ := h
  refine ⟨e,hm,fun j ↦ ?_⟩
  have hi := (S.componentIndex_range a ha ((idx) (e j))).mp ⟨e j,rfl⟩
  exact (C.refined_parameter V S a hg U hf φ ψ he _ hi).symm.trans (hs j)

end StarCoordinates

end ClassicalFPP.SectionEight
