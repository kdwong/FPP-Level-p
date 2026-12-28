import ClassicalFPP.CompactTypeHighestCoinvariants
import ClassicalFPP.RationalCompactGKModule

/-! Highest weights in the compact nilradical quotient. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  ((OT).action.toLinearMap.comp (Q.compactOppositeNilradical).incl.toLinearMap)

/-- Every nonzero vector of maximal grading survives the actual canonical
compact nilradical projection. Neither irreducibility nor a form is assumed. -/
theorem compactType_nilradicalProjection_ne_zero_of_maximal
    (z : ℂ) (hdiag : (⨆ t : ℂ, (T.action Q.compactGradingElement).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (T.action Q.compactGradingElement).eigenspace t = ⊥)
    (v : T.V) (hv : v ≠ 0) (hHv : T.action Q.compactGradingElement v = z • v) :
    (RT).mkQ v ≠ 0 := by
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  have hn : (Q.oppositeRadical.comap P.k.incl).toSubmodule ≤
      ⨆ w : {w : ℂ // w.re < 0}, Q.compactGradingAction.eigenspace (- -w.1) := by
    change Q.compactOppositeRadicalSubspace ≤ _
    rw [Q.compactOppositeRadicalSubspace_eq_gradingPart]
    refine iSup₂_le fun w hw ↦ le_iSup_of_le (⟨w, hw⟩ : {w : ℂ // w.re < 0}) ?_
    simp only [neg_neg]
    exact le_rfl
  have hR := negative_actionCoinvariantRelations_le_lower
    (Q.oppositeRadical.comap P.k.incl) Q.compactGradingElement
    (fun w : {w : ℂ // w.re < 0} ↦ -w.1)
    (fun w ↦ by simpa only [Complex.neg_re] using neg_pos.mpr w.property)
    hn z hdiag hmax
  change actionCoinvariantRelations
    (T.action.toLinearMap.comp (Q.oppositeRadical.comap P.k.incl).incl.toLinearMap) ≤
      ⨆ t ∈ {t : ℂ | t.re < z.re}, (T.action Q.compactGradingElement).eigenspace t at hR
  rw [← Q.compactType_nilradicalRelations_eq hC hB T] at hR
  have hd : Disjoint ((T.action Q.compactGradingElement).eigenspace z)
      (⨆ t ∈ {t : ℂ | t.re < z.re}, (T.action Q.compactGradingElement).eigenspace t) :=
    (T.action Q.compactGradingElement).eigenspaces_iSupIndep.disjoint_biSup (by simp)
  intro he
  have hmem : v ∈ (RT).mkQ.ker := he
  rw [Submodule.ker_mkQ] at hmem
  exact hv (Submodule.disjoint_def.mp (hd.mono_right hR) v
    (Module.End.mem_eigenspace_iff.mpr hHv) hmem)

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.BottomLayerCartan

universe u v
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {W : Type v} [AddCommGroup W] [Module ℂ W]

/-- The prescribed Levi highest-vector condition on an arbitrary rational
representation, with the same Cartan and positive tangent directions as
`IsLeviHighestWeight` for compact types. -/
def HasLeviHighestWeight (d : TauCeti.Comodule ℂ B W) (ξ : C.Weight) : Prop :=
  letI := d
  ∃ w : W, w ≠ 0 ∧
    (∀ H : D.h, lieAction (B := B) W (C.tangent H) w = ξ H • w) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
          lieAction (B := B) W Y w = 0

end ClassicalFPP.BottomLayerCartan

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (δ : CompactType A₀)

local notation "T" => P.compactTypeGKModule C.ambientPoints δ
local notation "OT" => Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints (T)

/-- The original highest weight passes to the actual rational quotient
whenever its grading is diagonalizable and the highest weight is maximal. -/
theorem compactType_nilradical_highest_of_grading (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ ξ)
    (hdiag : (⨆ t : ℂ, ((T).action Q.compactGradingElement).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, (ξ C.compactGrading).re < t.re →
      ((T).action Q.compactGradingElement).eigenspace t = ⊥) :
    C.HasLeviHighestWeight
      (Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints (OT)) ξ := by
  letI : FiniteDimensional ℂ (T).V := by
    change FiniteDimensional ℂ (Fin δ.dim → ℂ)
    infer_instance
  obtain ⟨v, hv, hcart, hpos⟩ :=
    (P.compactTypeGKModule_highest_iff C.ambientPoints D δ ξ).mp hδ
  have hG : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hHv : (T).action Q.compactGradingElement v = ξ C.compactGrading • v :=
    (congrArg (fun X : P.k ↦ (T).action X v) hG).trans (hcart C.compactGrading)
  exact Q.compactType_nilradicalProjection_highest C.ambientPoints C.leviPoints (T) C ξ v
    (Q.compactType_nilradicalProjection_ne_zero_of_maximal C.ambientPoints C.leviPoints
      (T) (ξ C.compactGrading) hdiag hmax v hv hHv) hcart hpos

end ClassicalFPP.ProperThetaStableParabolic
