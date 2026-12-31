import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStationaryInduction

/-! The split deformation has a real linear extension vanishing on the compact algebra. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)



omit [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem killing_conjugate (X Y : G) :
    κ (complexificationConjugation g X) (complexificationConjugation g Y) = conj (κ X Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul c x =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul d y =>
      have hK : κ = (killingForm ℝ g).baseChange ℂ := LieModule.traceForm_baseChange ℝ g g ℂ
      rw [hK,complexificationConjugation_tmul,complexificationConjugation_tmul,
        LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul]
      simp [Complex.real_smul]

variable (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)

def direction (I : Finset (Fin r)) : Dual ℂ (G) :=
  (parameter 2 (slope I)).comp (F.dualAxes a hs ho).coordinates

theorem direction_real (I : Finset (Fin r)) (X : G) :
    F.direction a hs ho I (complexificationConjugation g X) = conj (F.direction a hs ho I X) := by
  unfold direction parameter
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    map_sum,map_mul,map_ofNat,Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (2 * (slope I i:ℂ) * ·) ?_
  change κ ((κ (F.axis i) (F.axis i))⁻¹ • F.axis i) _ =
    conj (κ ((κ (F.axis i) (F.axis i))⁻¹ • F.axis i) _)
  have he : complexificationConjugation g (F.axis i) = F.axis i := F.real _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,map_inv₀]
  rw [←killing_conjugate,←killing_conjugate,he]

theorem direction_compact (I : Finset (Fin r)) (X : P.k) :
    F.direction a hs ho I X.val = 0 := by
  have he : (F.dualAxes a hs ho).coordinates X.val = 0 := by
    funext i
    let D := F.dualAxes a hs ho
    exact (LieModule.traceForm_comm ℂ (G) (G) (D.dual i) X.val).trans
      (P.compact_noncompact_killingForm X ⟨_,D.noncompact i⟩)
  exact (congrArg (parameter 2 (slope I)) he).trans (map_zero _)

#print axioms direction_real
#print axioms direction_compact
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
