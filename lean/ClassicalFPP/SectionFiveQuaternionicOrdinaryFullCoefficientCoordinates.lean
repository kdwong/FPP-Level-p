import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalizedLineCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTensor
import ClassicalFPP.PairTensorFoldLieCoordinates

/-! The full Lie and original compact actions of the actual external coefficient. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The differential of a raw symmetric line coefficient in its
prescribed complex symmetric tensor coordinates. -/
def quaternionicResidualOrdinaryRawLineDifferential (i : Fin s) (k : ℕ) :
    L →ₗ[ℂ] Module.End ℂ (Sym[ℂ]^k (ℂ × ℂ)) :=
  (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k).conj.toLinearMap.comp
    (quaternionicResidualOrdinarySymmetricLine s m i k).action.toLinearMap

/-- The raw line differential is precisely the symmetric differential
of the positive defining Levi block, on every vector. -/
theorem quaternionicResidualOrdinaryRawLineDifferential_apply
    (i : Fin s) (k : ℕ) (X : L) (z : Sym[ℂ]^k (ℂ × ℂ)) :
    quaternionicResidualOrdinaryRawLineDifferential s m i k X z =
      symmetricPowerDerivation ((LinearEquiv.finTwoArrow ℂ ℂ).conj
        (Matrix.toLinAlgEquiv' (quaternionicResidualOrdinaryPositiveLineMatrix s m i X))) k z := by
  let U := quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
  letI : FiniteDimensional ℂ U.V := quaternionicResidualOrdinaryFibreDefiningModule_finite s m d (d i)
  let E := quaternionicResidualRegularFibreCoordinates s m i
  let C := quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
  have h : C ((quaternionicResidualOrdinarySymmetricLine s m i k).action X (C.symm z)) =
      symmetricPowerDerivation (E.conj (U.action X)) k (C (C.symm z)) :=
    Representations.symmetricHomogeneousCoordinatesEquiv_action U E k X (C.symm z)
  change C ((quaternionicResidualOrdinarySymmetricLine s m i k).action X (C.symm z)) = _
  exact h.trans ((congrArg (symmetricPowerDerivation (E.conj (U.action X)) k)
    (C.apply_symm_apply z)).trans
      (congrArg (fun T : Module.End ℂ (ℂ × ℂ) ↦ symmetricPowerDerivation T k z)
        (quaternionicResidualRegularFibre_conj_action s m i X)))

local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam

/-- The finite tensor coordinate equivalence extending the prescribed
line coordinates and intertwining both the compact and Lie actions. -/
def quaternionicResidualOrdinaryFullCoefficientCoordinates (lam : Weight s) :
    (Z lam).V ≃ₗ[ℂ] (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  (pairTensorFoldEquivariantCoordinates
    (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))
    (fun i ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i))).val

local notation "C" lam => quaternionicResidualOrdinaryFullCoefficientCoordinates s m lam

/-- The sum of the compensating reduced-norm differentials on the
actual Levi, with trivial compact character. -/
def quaternionicResidualOrdinaryLeviParameters (lam : Weight s) (x : Fin s → ℝ) :
    PairCharacter M :=
  PairCharacter.finiteTrivialSum
    (fun i ↦ quaternionicResidualOrdinaryLineParameter s m i (x i - (lam i : ℝ) / 2))
    (fun _ ↦ rfl)

theorem quaternionicResidualOrdinaryLeviParameters_differential
    (lam : Weight s) (x : Fin s → ℝ) (X : L) :
    (quaternionicResidualOrdinaryLeviParameters s m lam x).differential X =
      ∑ i, (((x i : ℂ) - (lam i : ℂ) / 2) *
        (quaternionicResidualOrdinaryPositiveLineMatrix s m i X).trace) := by
  change (∑ i, (quaternionicResidualOrdinaryLineParameter
    s m i (x i - (lam i : ℝ) / 2)).differential.toLinearMap) X = _
  simp only [LinearMap.sum_apply, LieHom.coe_toLinearMap,
    quaternionicResidualOrdinaryLineParameter_differential,
    quaternionicResidualRegularFibreTrace_matrix,
    quaternionicResidualRegularFibreLieHom_canonical, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]

/-- The actual finite inducing joint module, including every continuous
line parameter and the trivial residual factor. -/
abbrev quaternionicResidualOrdinaryNormalizedCoefficient (lam : Weight s) (x : Fin s → ℝ) :
    Representations M :=
  pairCharacterTwist (quaternionicResidualOrdinaryLeviParameters s m lam x) (Z lam)

/-- The unnormalized finite coefficient has the full external tensor
Lie action in its already prescribed coordinates. -/
theorem quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action
    (lam : Weight s) (X : L) (v : (Z lam).V) :
    (C lam) ((Z lam).action X v) =
      piTensorProductDifferential
        (fun i ↦ quaternionicResidualOrdinaryRawLineDifferential s m i (lam i)) X ((C lam) v) := by
  exact (pairTensorFoldEquivariantCoordinates
    (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))
    (fun i ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i))).property.2
    (fun i ↦ quaternionicResidualOrdinaryRawLineDifferential s m i (lam i))
    (fun i Y u ↦ by
      let E := quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i)
      change E ((quaternionicResidualOrdinarySymmetricLine s m i (lam i)).action Y u) =
        E ((quaternionicResidualOrdinarySymmetricLine s m i (lam i)).action Y (E.symm (E u)))
      exact congrArg (fun w ↦ E ((quaternionicResidualOrdinarySymmetricLine s m i (lam i)).action Y w))
        (E.symm_apply_apply u).symm) X v

/-- Every element of the actual Levi acts by the external symmetric
differential plus the sum of the prescribed reduced-norm differentials.
The raw line differentials are the explicit positive-block operators
identified above; no Lie comparison is assumed. -/
theorem quaternionicResidualOrdinaryNormalizedCoefficientCoordinates_action
    (lam : Weight s) (x : Fin s → ℝ) (X : L)
    (v : (Z lam).V) :
    (C lam) ((quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action X v) =
      piTensorProductDifferential
        (fun i ↦ quaternionicResidualOrdinaryRawLineDifferential s m i (lam i)) X ((C lam) v) +
      (∑ i, (((x i : ℂ) - (lam i : ℂ) / 2) *
        (quaternionicResidualOrdinaryPositiveLineMatrix s m i X).trace)) • (C lam) v := by
  let χ := quaternionicResidualOrdinaryLeviParameters s m lam x
  have h := pairCharacterTwist_action χ (Z lam) X v
  have he := congrArg (fun w : (Z lam).V ↦ (C lam) w) h
  change (C lam) ((quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action X v) =
    (C lam) ((Z lam).action X v + χ.differential X • v) at he
  exact he.trans (((C lam).map_add _ _).trans
    (congrArg₂ (fun u w ↦ u + w)
      (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action s m lam X v)
      (((C lam).map_smul _ _).trans (congrArg (fun c : ℂ ↦ c • (C lam) v)
        (quaternionicResidualOrdinaryLeviParameters_differential s m lam x X)))))

open private symmetric_at_unitary from ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTensor

/-- On the prescribed original compact product, the normalized finite
coefficient has exactly the literal quaternionic external tensor action. -/
theorem quaternionicResidualOrdinaryNormalizedCoefficientCoordinates_atOriginalCompact
    (lam : Weight s) (x : Fin s → ℝ)
    (g : (Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m)
    (v : (Z lam).V) :
    (C lam) (atPoint (quaternionicResidualOrdinaryOriginalCompactEval s m g)
      (quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).coaction v) =
        quaternionicResidualCompactCoefficient lam x g ((C lam) v) := by
  let χ := quaternionicResidualOrdinaryLeviParameters s m lam x
  let p := quaternionicResidualOrdinaryOriginalCompactEval s m g
  have hχ : (χ.value : B) = 1 := rfl
  have hc : p (χ.value : B) = 1 := (congrArg p hχ).trans (map_one p)
  have h := (pairCharacterTwist_atPoint χ (Z lam) p v).trans
    ((congrArg (fun c : ℂ ↦ c • atPoint p (Z lam).coaction v) hc).trans (one_smul ℂ _))
  refine (congrArg (fun w : (Z lam).V ↦ (C lam) w) h).trans ?_
  have he := (pairTensorFoldEquivariantCoordinates
    (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))
    (fun i ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i))).property.1 p
    (fun i ↦ quaternionicLineComplexSymmetricPower (lam i) (quaternionicCompactLineUnits (g.1 i)))
    (fun i ↦ symmetric_at_unitary s m i (lam i) g)
  exact (LinearMap.congr_fun he v).trans
    (congrArg (fun f ↦ f ((C lam) v)) (quaternionicResidualCompactCoefficient_apply lam x g)).symm

end ClassicalFPP.SectionFive
