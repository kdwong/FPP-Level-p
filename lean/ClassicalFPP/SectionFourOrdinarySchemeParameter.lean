import ClassicalFPP.SectionFourOrdinaryFlagSmoothScheme
import ClassicalFPP.SectionFourOrdinaryFlagParameter

/-! The continuous inducing differential on the actual smooth parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "C" => centralRealCartanChange s hs

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The determinant inducing character on the actual real points of the
smooth ordinary parabolic scheme. -/
def centralOrdinarySchemeParameterCharacter (x : centralSplitFunctions s hs)
    (F : SplitFlagSmoothScheme x.val) (ν : Module.Dual ℂ (G).splitSpace) :
    (pt ⟶ (F.parabolic : Grp (Over Base)).X) →* ℂˣ :=
  (centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν).comp
    (F.originalParabolicRealEquiv hs).toMonoidHom

/-- Along the analytic one-parameter subgroup of any real parabolic
tangent, the continuous character has precisely the inducing differential
specified by the ordinary induction datum. -/
theorem centralOrdinarySchemeParameterCharacter_hasDerivAt
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (F : SplitFlagSmoothScheme x.val) (ν : Module.Dual ℂ (G).splitSpace) (X : F.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx F X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    HasDerivAt (fun t : ℝ ↦ (centralOrdinarySchemeParameterCharacter hs hpos mu hmu hlen hform x F ν
      (F.parabolicRealExp (t • X)) : ℂ)) ((J.data.outerSplit.character ν).differential Z) 0 := by
  intro Y Z
  let f (t : ℝ) := F.originalParabolicRealEquiv hs (F.parabolicRealExp (t • X))
  have hf : f 0 = 1 := by
    change F.originalParabolicRealEquiv hs (F.parabolicRealExp (0 • X)) = 1
    rw [zero_smul, F.parabolicRealExp_zero, map_one]
  let e := centralOrdinaryRealParabolicMixedLieEquiv hs hpos mu hmu hlen hform J x hx
  have hY : (F.parabolicRealLieEquiv X).val.val = ((C)⁻¹).val * Y.val.val * (C).val := by
    have h : e Y = F.parabolicRealLieEquiv X := e.apply_symm_apply (F.parabolicRealLieEquiv X)
    rw [← h, centralOrdinaryRealParabolicMixedLieEquiv_apply, centralRealSplitFrameLieEquiv_matrix]
  have hm (t : ℝ) : ((C)⁻¹).val * (f t).val.val * (C).val =
      (F.parabolicRealEquiv (F.parabolicRealExp (t • X))).val.val := by
    let i := centralRealSplitFlagMixedEquiv hs x.val
    have h := congrArg (fun p : symplecticSplitFlagParabolic x.val ↦ p.val.val)
      (i.apply_symm_apply (F.parabolicRealEquiv (F.parabolicRealExp (t • X))))
    change ((C)⁻¹).val * (f t).val.val * (((C)⁻¹)⁻¹).val = _ at h
    simpa only [inv_inv] using h
  have hcurve : (fun t ↦ ((C)⁻¹).val * (f t).val.val * (C).val) =
      fun t : ℝ ↦ NormedSpace.exp (t • (((C)⁻¹).val * Y.val.val * (C).val)) := by
    funext t
    rw [hm, F.parabolicRealExp_matrix, map_smul]
    change NormedSpace.exp (t • (F.parabolicRealLieEquiv X).val.val) = _
    rw [hY]
  rw [J.data.outerSplit.differential, J.outer_split]
  change HasDerivAt (fun t ↦ (centralOrdinaryFlagParameterCharacter hs hpos mu hmu hlen hform x ν (f t) : ℂ)) _ 0
  apply centralOrdinaryFlagParameterCharacter_hasDerivAt hs hpos mu hmu hlen hform J x hx ν f Y.val hf
  rw [hcurve]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const (((C)⁻¹).val * Y.val.val * (C).val) (0 : ℝ)

end ClassicalFPP.SectionFour
