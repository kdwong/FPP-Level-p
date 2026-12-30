import ClassicalFPP.SectionEightComponentLabels
import ClassicalFPP.SectionEightUnitaryShift

/-! The normalized infinitesimal character on the component in the two rows. -/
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

def oriented (ν : Module.Dual ℂ D.h) (i : Fin n) : ℝ :=
  S.orientation i * (C.basis.repr ν i).re

def componentParameter (ν : Module.Dual ℂ D.h) (u : ℝ) (x : Fin p₀ ⊕ Fin q₀) : ℝ :=
  C.oriented S ν (S.componentIndex a x) + u

include ha in
theorem componentParameter_top (ν : Module.Dual ℂ D.h) (u : ℝ) (i : Fin p₀) :
    C.componentParameter S a ν u (.inl i) = (C.componentWeight S a ν u).top i := by
  simp [componentParameter,oriented,Sites.componentIndex,Sites.orientation,
    (S.top_positive a ha i).le,componentWeight]

include ha in
theorem componentParameter_bottom (ν : Module.Dual ℂ D.h) (u : ℝ) (j : Fin q₀) :
    C.componentParameter S a ν u (.inr j) = (C.componentWeight S a ν u).bottom j := by
  simp [componentParameter,oriented,Sites.componentIndex,Sites.orientation,
    (S.bottom_negative a ha j).not_ge,componentWeight]

include hg ha in
theorem oriented_radical (x : Fin p₀ ⊕ Fin q₀) :
    C.oriented S (Q.rhoU.comp V.includeCompact) (S.componentIndex a x) =
      S.componentTrace a ha / 2 := by
  cases x with
  | inl i =>
    have h := congrArg Complex.re (C.top_radical V S hg a ha i)
    rw [two_smul,map_add,Finsupp.add_apply,Complex.add_re,Complex.ofReal_re] at h
    change S.orientation ((t₀) i) * (C.basis.repr _ ((t₀) i)).re = _
    rw [Sites.orientation,if_pos (S.top_positive a ha i).le,one_mul]
    linarith
  | inr j =>
    have h := congrArg Complex.re (C.bottom_radical V S hg a ha j)
    rw [two_smul,map_add,Finsupp.add_apply,Complex.add_re,Complex.neg_re,Complex.ofReal_re] at h
    change S.orientation ((b₀) j) * (C.basis.repr _ ((b₀) j)).re = _
    rw [Sites.orientation,if_neg (S.bottom_negative a ha j).not_ge,neg_one_mul]
    linarith

include hg ha in
theorem component_parameter_shift (ν : Module.Dual ℂ D.h) (u : ℝ) :
    (fun x ↦ C.oriented S (ν + Q.rhoU.comp V.includeCompact) (S.componentIndex a x) +
      S.componentShift a ha (S.componentTrace a ha - u)) = C.componentParameter S a ν u := by
  funext x
  have h := C.oriented_radical V S hg a ha x
  rw [S.component_shift_eq]
  simp only [componentParameter,oriented,map_add,Finsupp.add_apply,Complex.add_re,mul_add] at h ⊢
  linarith

end StarCoordinates

end ClassicalFPP.SectionEight
