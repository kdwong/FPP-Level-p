import ClassicalFPP.SectionEightComponentCartan
import ClassicalFPP.SectionEightUnitaryShift

/-! Restriction of a compact weight and removal of a common determinant twist. -/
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

local notation "z₀" => Finset.card (contentLocalComplementSet (Sites.unitaryGrade S) a)
local notation "axes₀" => Equiv.symm (contentLocalProductAxes (Sites.unitaryGrade S) a ha)
namespace StarCoordinates

/-- The lower row has negative sign in the unfolded Cartan. -/
def componentDual (w : UnitaryWeight p₀ q₀) : Module.Dual ℂ D.h :=
  (∑ i, (w.top i : ℂ) • C.basis ((t₀) i)) -
    ∑ j, (w.bottom j : ℂ) • C.basis ((b₀) j)

def componentTwist (u : ℝ) : Module.Dual ℂ D.h :=
  -C.componentDual S a ⟨fun _ ↦ u,fun _ ↦ u⟩

theorem untwisted_dual (w : UnitaryWeight p₀ q₀) (u : ℝ) (H : D.h) :
    (C.componentDual S a w + C.componentTwist S a u) H =
      (∑ i, ((w.top i : ℂ) - u) * C.basis ((t₀) i) H) +
      ∑ j, ((w.bottom j : ℂ) - u) * (-C.basis ((b₀) j) H) := by
  simp only [componentTwist,componentDual,LinearMap.add_apply,LinearMap.neg_apply,
    LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    sub_mul,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  abel

include ha in
theorem componentCartan_eval (ξ : Module.Dual ℂ D.h) (H : D.h) :
    ξ (C.componentCartan S a H) =
      (∑ i, C.basis.repr ξ ((t₀) i) * C.basis ((t₀) i) H) +
      ∑ j, C.basis.repr ξ ((b₀) j) * C.basis ((b₀) j) H := by
  let e : (Fin p₀ ⊕ Fin q₀) ⊕ Fin z₀ ≃ Fin n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin z₀))).trans (axes₀)
  have he := DFunLike.congr_fun (C.basis.sum_repr ξ) (C.componentCartan S a H)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,C.basis_apply] at he
  rw [← Equiv.sum_comp e (fun i ↦ C.basis.repr ξ i * C.coords (C.componentCartan S a H) i),
    Fintype.sum_sum_type,Fintype.sum_sum_type] at he
  have hz (j : Fin z₀) : C.coords (C.componentCartan S a H) ((axes₀) (.inr j)) = 0 := by
    rw [C.componentCartan_apply,if_neg (contentLocalProductAxes_complement S.unitaryGrade a ha j)]
  simpa only [e,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
    Equiv.refl_apply,contentLocalProductAxes_top,contentLocalProductAxes_bottom,
    C.componentCartan_top S a ha,C.componentCartan_bottom S a ha,hz,mul_zero,
    Finset.sum_const_zero,add_zero,C.basis_apply] using he.symm

include ha in
theorem componentDual_eval (ξ : Module.Dual ℂ D.h) (u : ℝ)
    (ht : ∀ i, (C.basis.repr ξ ((t₀) i)).im = 0)
    (hb : ∀ j, (C.basis.repr ξ ((b₀) j)).im = 0) (H : D.h) :
    ξ (C.componentCartan S a H) =
      (C.componentDual S a (C.componentWeight S a ξ u) + C.componentTwist S a u) H := by
  rw [C.componentCartan_eval S a ha,C.untwisted_dual]
  have hr (z : ℂ) (hz : z.im = 0) : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [hz]
  simp only [componentWeight,Complex.ofReal_add,Complex.ofReal_neg,add_sub_cancel_right,
    neg_mul_neg,hr _ (ht _),hr _ (hb _)]

end StarCoordinates

end ClassicalFPP.SectionEight
