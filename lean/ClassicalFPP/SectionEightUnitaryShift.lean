import ClassicalFPP.SectionEightUnitaryRadical
import ClassicalFPP.SectionEightUnitaryCompactRho
import ClassicalFPP.SectionEightUnitaryCentres
import ClassicalFPP.CompactChamberHalfSum

/-! The two compact shifts give a single determinant translation. -/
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


namespace Sites

theorem component_shift_eq (u : ℝ) :
    S.componentShift a ha (S.componentTrace a ha - u) = u - S.componentTrace a ha / 2 := by
  unfold componentShift componentTrace
  ring

end Sites

namespace StarCoordinates

/-- Restriction of the compact weight followed by the determinant twist.
The lower row is read in reversed order with its sign changed. -/
def componentWeight (ξ : Module.Dual ℂ D.h) (u : ℝ) : UnitaryWeight p₀ q₀ where
  top i := (C.basis.repr ξ ((t₀) i)).re + u
  bottom j := -(C.basis.repr ξ ((b₀) j)).re + u

variable (ξ : Module.Dual ℂ D.h)
  (he : ξ + 2 • V.leviRhoCompact =
    C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact)) (u : ℝ)

include hg he in
theorem component_top_site (i : Fin p₀) :
    (S.radius ((t₀) i) : ℝ) / 2 =
      unitaryTopSite (C.componentWeight S a ξ u) i + (S.componentTrace a ha - u) := by
  have h := congrArg (fun v ↦ C.basis.repr v ((t₀) i)) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,
    C.unitary_compact_level V S hg a,C.top_radical V S hg a ha,weight,
    realCoordinateWeightMap_coefficients] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.mul_re] at hr
  simp only [unitaryTopSite,componentWeight,Sites.radius,abs_of_pos (S.top_positive a ha i)]
  linarith

include hg he in
theorem component_bottom_site (j : Fin q₀) :
    (S.radius ((b₀) j) : ℝ) / 2 =
      unitaryBottomSite (C.componentWeight S a ξ u) j + (S.componentTrace a ha - u) := by
  have h := congrArg (fun v ↦ C.basis.repr v ((b₀) j)) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,
    C.bottom_compact_level V S hg a,C.bottom_radical V S hg a ha,weight,
    realCoordinateWeightMap_coefficients] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.mul_re] at hr
  simp only [unitaryBottomSite,componentWeight,Sites.radius,abs_of_neg (S.bottom_negative a ha j),Int.cast_neg]
  linarith

theorem shifted_lowest_at_component {m : Fin n → ℤ} (hm : Antitone m)
    (hp : ∀ i j, m i % 2 = m j % 2) (hξ : C.weight m = ξ + V.noncompactShift) :
    ξ + 2 • V.leviRhoCompact =
      C.weight (Sites.ofWeight m hm hp).val - 2 • (Q.rhoU.comp V.includeCompact) := by
  rw [← C.shifted_weight hm hp]
  exact V.shifted_compact_weight_eq (C.weight m) ξ hξ

end StarCoordinates

end ClassicalFPP.SectionEight
