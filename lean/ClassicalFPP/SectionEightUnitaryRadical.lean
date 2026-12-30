import ClassicalFPP.SectionEightUnitaryTrace
import ClassicalFPP.SectionEightRadicalShift
import ClassicalFPP.PairedIncidentCount

/-! The contribution of the radical to the two rows of a positive unitary component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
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
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a


namespace StarCoordinates

theorem double_radical (k : Fin n) :
    C.basis.repr (2 • (Q.rhoU.comp V.includeCompact)) k =
      doubleRadical (fun i ↦ (C.basis i V.compactGrading).re) k := by
  let G : Module.Dual ℂ D.h →ₗ[ℂ] ℂ := LinearMap.applyₗ V.compactGrading
  have hα (u : Q.C.h.root) : G (V.root u) = u.1 Q.grading := by
    change Q.C.rootSystem.root u (V.includeCompact V.compactGrading) = _
    rw [V.grading_eq]
    rfl
  have he : Q.rhoU.comp V.includeCompact =
      (1 / 2 : ℂ) • ∑ u ∈ Finset.univ.filter (fun u ↦ 0 < (G (V.root u)).re), V.root u := by
    simp_rw [hα]
    ext H
    simp only [ProperThetaStableParabolic.rhoU,BottomLayerCartan.root,
      LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [he,two_smul,← add_smul,show (1/2 : ℂ) + 1/2 = 1 by norm_num,one_smul,
    orthogonal_radical_coefficient (Fin 0) C.basis k V.root
      (C.root_injective V) (C.restricted_range V) G,if_neg (not_nonempty_iff.mpr inferInstance),add_zero]
  <;> rfl

include hg in
theorem unitary_radical (i : Fin n) :
    C.basis.repr (2 • (Q.rhoU.comp V.includeCompact)) i =
      doubleRadical S.unitaryGrade i := by
  rw [C.double_radical,hg]
  simp only [C.diagonalElement_apply,Complex.ofReal_re]

include hg in
theorem top_radical (i : Fin p₀) :
    C.basis.repr (2 • (Q.rhoU.comp V.includeCompact)) ((t₀) i) =
      (S.componentTrace a ha : ℂ) := by
  rw [C.unitary_radical V S hg,
    doubleRadical_positive S.unitaryGrade _ ha (contentLevelIndex_level S.unitaryGrade a i),
    S.level_trace a ha]

include hg in
theorem bottom_radical (j : Fin q₀) :
    C.basis.repr (2 • (Q.rhoU.comp V.includeCompact)) ((b₀) j) =
      -(S.componentTrace a ha : ℂ) := by
  rw [C.unitary_radical V S hg,
    doubleRadical_negative S.unitaryGrade _ ha (contentNegativeLevelIndex_level S.unitaryGrade a j),
    S.level_trace a ha]

end StarCoordinates

end ClassicalFPP.SectionEight
