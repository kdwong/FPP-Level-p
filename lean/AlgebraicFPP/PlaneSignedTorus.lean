import SharedGK.Modules.Basic
import AlgebraicFPP.SpinTorusSquare
import AlgebraicFPP.OrthogonalPlaneSigns

/-! Changing the orientation of a compact rotation preserves the
central full turn, also when the weight lattice is half-integral. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix

namespace SpinTorus
variable {I : Type} (s : I → Bool)
local notation "T" => DiagonalLaurentCoordinate I

def reverseExponents : (I → ℤ) →+ (I → ℤ) where
  toFun x i := if s i then -x i else x i
  map_zero' := by ext; simp
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> abel

def reverseAxes : T →ₐc[ℂ] T :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (reverseExponents s)

theorem reverse_monomial (m : I → ℤ) :
    reverseAxes s (diagonalLaurentMonomial m) = diagonalLaurentMonomial (reverseExponents s m) :=
  AddMonoidAlgebra.mapDomainBialgHom_single (R := ℂ) (reverseExponents s) m 1

theorem reverse_half_turn (i : I) (x : T) : halfTurn i (reverseAxes s x) = halfTurn i x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single m z =>
    have h : (AddMonoidAlgebra.single m z : T) = z • diagonalLaurentMonomial m := by
      simp [AddMonoidAlgebra.smul_single]
    rw [h,map_smul,map_smul,map_smul,reverse_monomial,halfTurn_monomial,halfTurn_monomial]
    change z • ((-1 : ℂ) ^ (if s i then -m i else m i)) = _
    split
    · rw [zpow_neg,← inv_zpow,inv_neg,inv_one]
    rfl

theorem reverse_tangent (i : I) :
    coordinateTangentMap (reverseAxes s) (diagonalLaurentTangent i) =
      if s i then -diagonalLaurentTangent i else diagonalLaurentTangent i := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional]
  apply LinearMap.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single m z =>
    have h : (AddMonoidAlgebra.single m z : T) = z • diagonalLaurentMonomial m := by
      simp [AddMonoidAlgebra.smul_single]
    rw [h,map_smul,map_smul]
    congr 1
    rw [LinearMap.comp_apply]
    change diagonalLaurentExponent i (reverseAxes s (diagonalLaurentMonomial m)) = _
    rw [reverse_monomial,diagonalLaurentExponent_monomial]
    change (((if s i then -m i else m i) : ℤ) : ℂ) = _
    split
    · rw [Int.cast_neg, ← diagonalLaurentExponent_monomial,← diagonalLaurentTangent_functional]
      exact (map_neg (Coalgebra.counit : T →ₗ[ℂ] ℂ) ((diagonalLaurentTangent i).val
        (diagonalLaurentMonomial m))).symm
    rw [diagonalLaurentTangent_functional,diagonalLaurentExponent_monomial]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  {V : Type} [AddCommGroup V] [Module ℂ V] (E : Basis I ℂ V)

def orientedBasis := E.unitsSMul (fun i ↦ if s i then (-1 : ℂˣ) else 1)

theorem orientedBasis_apply (i : I) :
    orientedBasis s E i = if s i then -E i else E i := by
  rw [orientedBasis,Basis.unitsSMul_apply]
  split <;> simp [Units.smul_def]

def reorient [Fintype I] [DecidableEq I] {B : Basis I ℂ D.h} (R : SpinTorus D B) :
    SpinTorus D (orientedBasis s B) where
  restrict := (reverseAxes s).comp R.restrict
  z := R.z
  full_rotation i := by
    apply AlgHom.ext
    intro x
    exact (reverse_half_turn s i (R.restrict x)).trans (DFunLike.congr_fun (R.full_rotation i) x)
  tangent i := by
    rw [coordinateTangentMap_comp,LieHom.comp_apply,reverse_tangent,orientedBasis_apply]
    split <;> simp [R.tangent]

#print axioms reorient
end SpinTorus
end ClassicalFPP.SectionSeven
