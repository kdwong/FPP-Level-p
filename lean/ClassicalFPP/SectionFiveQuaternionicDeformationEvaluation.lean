import ClassicalFPP.SectionFiveQuaternionicNormalizedEvaluation
import ClassicalFPP.SectionFiveQuaternionicDeformationCharacter
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.OrdinaryInductionEvaluation

/-! The original normalized induction and its actual affine action along the moving ray. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient
  OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable {s m : ℕ} {lam : Fin s → ℕ}
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "q" => (N).parabolicData.parabolic
local notation "π" => (N).parabolicData.projection
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" x => quaternionicResidualOrdinaryStandardParameters s m lam x

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The differential includes precisely the degree compensation of the
original inducing coefficient $\sigma_{\lambda_i}\operatorname{Nrd}^{x_i}$. -/
theorem quaternionicResidualOrdinaryStandardParameters_differential
    (x : Fin s → ℝ) (X : q) :
    (χ x).differential X =
      ∑ i, ((x i - (lam i : ℝ) / 2 : ℝ) : ℂ) *
        quaternionicResidualRegularFibreTrace s m i ((π) X) := by
  have h := congrArg
    (fun ψ : PairCharacter (N).parabolicData.parabolicPair ↦ ψ.differential X)
    (quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m lam x)
  refine h.trans ((quaternionicResidualOrdinaryLeviParameters_differential
    s m lam x ((π) X)).trans ?_)
  simp only [quaternionicResidualRegularFibreTrace_matrix,
    quaternionicResidualRegularFibreLieHom_canonical, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]

namespace QuaternionicDeformationParameters

variable (D : QuaternionicDeformationParameters s m lam)

/-- The actual moving trace functional on the prescribed normalized
ordinary parabolic, using that induction datum's own Levi projection. -/
def standardMovingDifferential : Module.Dual ℂ q :=
  ∑ i ∈ D.moving, (quaternionicResidualRegularFibreTrace s m i).comp (π).toLinearMap

theorem standardMovingDifferential_apply (X : q) :
    D.standardMovingDifferential X =
      ∑ i ∈ D.moving, quaternionicResidualRegularFibreTrace s m i ((π) X) := by
  simp only [standardMovingDifferential, LinearMap.sum_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap]

/-- The compensating compact degree is constant along the ray, so the
actual parameter differential changes by exactly the moving trace. -/
theorem standardParametersAt_differential (v : ℝ) (X : q) :
    (χ (D.exponentsAt v)).differential X - (χ D.exponents).differential X =
      (v : ℂ) * D.standardMovingDifferential X := by
  refine (D.normalizedStandardParametersAt_differential v X).trans ?_
  exact congrArg (fun z : ℂ ↦ (v : ℂ) * z)
    ((quaternionicMovingBlockTrace_normalizedProjection m D.moving X).symm.trans
      ((quaternionicMovingBlockTrace_original m D.moving ((π) X)).trans
        (D.standardMovingDifferential_apply X).symm))

/-- Section 4's evaluation identity gives the exact change of the
original normalized induced action on vectors with the same fibre value. -/
theorem standardEvaluation_action_sub (v : ℝ) (X : q)
    (f₀ : (quaternionicResidualOrdinaryStandardModule s m lam D.exponents).V)
    (fᵥ : (quaternionicResidualOrdinaryStandardModule s m lam (D.exponentsAt v)).V)
    (he : (N).parameterEvaluation (P).preservesBracket (χ D.exponents) Z f₀ =
      (N).parameterEvaluation (P).preservesBracket (χ (D.exponentsAt v)) Z fᵥ) :
    (N).parameterEvaluation (P).preservesBracket (χ (D.exponentsAt v)) Z
        ((quaternionicResidualOrdinaryStandardModule s m lam (D.exponentsAt v)).action X.val fᵥ) -
      (N).parameterEvaluation (P).preservesBracket (χ D.exponents) Z
        ((quaternionicResidualOrdinaryStandardModule s m lam D.exponents).action X.val f₀) =
      ((v : ℂ) * D.standardMovingDifferential X) •
        (N).parameterEvaluation (P).preservesBracket (χ D.exponents) Z f₀ := by
  exact ((N).parameterEvaluation_action_sub (P).preservesBracket Z X f₀ fᵥ he).trans
    (congrArg (fun c : ℂ ↦ c •
      (N).parameterEvaluation (P).preservesBracket (χ D.exponents) Z f₀)
        (D.standardParametersAt_differential v X))

end QuaternionicDeformationParameters
end ClassicalFPP.SectionFive
