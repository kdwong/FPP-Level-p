import AlgebraicFPP.Symplectic.CoordinateParabolic
import ClassicalFPP.ParabolicRationalNormalization

/-! The two parts of the nilradical determinant in new coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B

namespace ParabolicCoordinates
variable (d : ParabolicCoordinates R U)


theorem radical_lie (x : U.q) (v : U.u) :
    d.radical (U.radicalAction x v) = R.radicalAction (d.parabolic x) (d.radical v) := by
  apply Subtype.ext
  rw [← d.radical_eq,U.radical_lie,R.radical_lie,← d.parabolic_eq,← d.radical_eq]
  exact d.lie.map_lie'

theorem radical_trace (x : U.q) :
    LinearMap.trace ℂ U.u (U.radicalAction x) =
      LinearMap.trace ℂ R.u (R.radicalAction (d.parabolic x)) := by
  have hc : d.radical.conj (U.radicalAction x) = R.radicalAction (d.parabolic x) := by
    apply LinearMap.ext
    intro v
    change d.radical (U.radicalAction x (d.radical.symm v)) = _
    rw [d.radical_lie,LinearEquiv.apply_symm_apply]
  rw [← hc,LinearMap.trace_conj']

theorem radical_point (p : J →ₐ[ℂ] ℂ) (v : U.u) :
    d.radical (atPoint p U.radicalCoaction v) =
      atPoint (p.comp d.subgroup.toBialgHom.toAlgHom) R.radicalCoaction (d.radical v) := by
  let q := p.comp d.subgroup.toBialgHom.toAlgHom
  have h₁ := atPoint_natural p (c := U.radicalCoaction) (d := U.ambientPair.adjoint)
    U.u.incl.toLinearMap U.radical_adjoint v
  have h₂ := atPoint_natural q (c := R.radicalCoaction) (d := R.ambientPair.adjoint)
    R.u.incl.toLinearMap R.radical_adjoint (d.radical v)
  apply Subtype.ext
  rw [← d.radical_eq]
  change d.lie (U.u.incl.toLinearMap (atPoint p U.radicalCoaction v)) =
    R.u.incl.toLinearMap (atPoint q R.radicalCoaction (d.radical v))
  rw [← h₁,← h₂,d.ambient.adjoint]
  exact congrArg (atPoint q R.ambientPair.adjoint) (d.radical_eq v)

theorem radical_determinant (p : J →ₐ[ℂ] ℂ) :
    p U.determinantCharacter =
      (p.comp d.subgroup.toBialgHom.toAlgHom) R.determinantCharacter := by
  let q := p.comp d.subgroup.toBialgHom.toAlgHom
  have hc : d.radical.conj (atPoint p U.radicalCoaction) =
      atPoint q R.radicalCoaction := by
    apply LinearMap.ext
    intro v
    change d.radical (atPoint p U.radicalCoaction (d.radical.symm v)) = _
    rw [d.radical_point,LinearEquiv.apply_symm_apply]
  have he : (atPoint p U.radicalCoaction).det = p U.determinantCharacter := by
    unfold ProperThetaStableParabolic.determinantCharacter
    exact det_atPoint p U.radicalCoaction
  have hf : (atPoint q R.radicalCoaction).det = q R.determinantCharacter := by
    unfold ProperThetaStableParabolic.determinantCharacter
    exact det_atPoint q R.radicalCoaction
  exact he.symm.trans ((LinearMap.det_conj _ d.radical).symm.trans
    ((congrArg (fun x : Module.End ℂ R.u ↦ x.det) hc).trans hf))

end ParabolicCoordinates
end ClassicalFPP
