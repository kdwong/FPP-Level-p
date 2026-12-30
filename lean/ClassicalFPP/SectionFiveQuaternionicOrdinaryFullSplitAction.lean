import ClassicalFPP.SectionFiveQuaternionicOrdinaryArbitrarySplit
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates

/-! The full original inducing coefficient on arbitrary split directions.

The prescribed tensor coordinates and the original compensated character
are retained, including the trivial residual coefficient and the empty
tensor. Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

private theorem piTensorDifferential_scalar
    {I L : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid L] [Module ℂ L]
    {V : I → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (D : ∀ i, L →ₗ[ℂ] Module.End ℂ (V i)) (X : L) (c : I → ℂ)
    (h : ∀ i v, D i X v = c i • v) (z : ⨂[ℂ] i, V i) :
    piTensorProductDifferential D X z = (∑ i, c i) • z := by
  have hp (v : ∀ i, V i) :
      (∑ i, PiTensorProduct.tprod ℂ (Function.update v i (D i X (v i)))) =
        (∑ i, c i) • PiTensorProduct.tprod ℂ v := by
    simp only [h, MultilinearMap.map_update_smul, Function.update_eq_self, Finset.sum_smul]
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [map_smul, piTensorProductDifferential_tprod, hp]
    exact smul_comm a _ _
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySplitLeviElement
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "C" lam => quaternionicResidualOrdinaryFullCoefficientCoordinates s m lam
local notation "X" t => quaternionicResidualOrdinarySplitLeviElement s m t

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private theorem rawLineDifferential_split_scalar (i : Fin s) (k : ℕ)
    (t : Fin s → ℝ) (z : Sym[ℂ]^k (ℂ × ℂ)) :
    quaternionicResidualOrdinaryRawLineDifferential s m i k (X t) z =
      ((k : ℂ) * (t i : ℂ)) • z := by
  let E := quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
  change E ((quaternionicResidualOrdinarySymmetricLine s m i k).action (X t) (E.symm z)) = _
  have h := congrArg E
    (quaternionicResidualOrdinarySymmetricLine_arbitrary_split_action s m i k t (E.symm z))
  exact h.trans ((E.map_smul ((k : ℂ) * (t i : ℂ)) (E.symm z)).trans
    (congrArg (fun w ↦ ((k : ℂ) * (t i : ℂ)) • w) (E.apply_symm_apply z)))

/-- The full raw original coefficient has the sum of its actual
homogeneous split degrees, in every rank. -/
theorem quaternionicResidualOrdinarySymmetricCoefficient_arbitrary_split_action
    (lam : Weight s) (t : Fin s → ℝ) (v : (Z lam).V) :
    (Z lam).action (X t) v = (∑ i, (lam i : ℂ) * (t i : ℂ)) • v := by
  have h := piTensorDifferential_scalar
    (fun i ↦ quaternionicResidualOrdinaryRawLineDifferential s m i (lam i)) (X t)
    (fun i ↦ (lam i : ℂ) * (t i : ℂ))
    (fun i z ↦ rawLineDifferential_split_scalar s m i (lam i) t z) ((C lam) v)
  exact (C lam).injective
    ((quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action s m lam (X t) v).trans
      (h.trans ((C lam).map_smul (∑ i, (lam i : ℂ) * (t i : ℂ)) v).symm))

/-- The original compensating character has its prescribed full split
differential on every original split direction. -/
theorem quaternionicResidualOrdinaryLeviParameters_arbitrary_split
    (lam : Weight s) (x t : Fin s → ℝ) :
    (quaternionicResidualOrdinaryLeviParameters s m lam x).differential (X t) =
      ∑ i, ((x i : ℂ) - (lam i : ℂ) / 2) * (2 * (t i : ℂ)) := by
  change (∑ i, (quaternionicResidualOrdinaryLineParameter
    s m i (x i - (lam i : ℝ) / 2)).differential.toLinearMap) (X t) = _
  simp only [LinearMap.sum_apply, LieHom.coe_toLinearMap,
    quaternionicResidualOrdinaryLineParameter_differential,
    quaternionicResidualRegularFibreTrace_arbitrary_split, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]

/-- On the full actual normalized inducing coefficient, every original
split direction acts by the continuous exponent alone. All homogeneous
degrees cancel against the prescribed character. -/
theorem quaternionicResidualOrdinaryNormalizedCoefficient_arbitrary_split_action
    (lam : Weight s) (x t : Fin s → ℝ) (v : (Z lam).V) :
    (quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action (X t) v =
      (∑ i, 2 * (x i : ℂ) * (t i : ℂ)) • v := by
  have hsum : (∑ i, (lam i : ℂ) * (t i : ℂ)) +
      (∑ i, ((x i : ℂ) - (lam i : ℂ) / 2) * (2 * (t i : ℂ))) =
      ∑ i, 2 * (x i : ℂ) * (t i : ℂ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (pairCharacterTwist_action
    (quaternionicResidualOrdinaryLeviParameters s m lam x) (Z lam) (X t) v).trans
    ((congrArg₂ (fun u w : (Z lam).V ↦ u + w)
      (quaternionicResidualOrdinarySymmetricCoefficient_arbitrary_split_action s m lam t v)
      (congrArg (fun c : ℂ ↦ c • v)
        (quaternionicResidualOrdinaryLeviParameters_arbitrary_split s m lam x t))).trans
      ((add_smul (∑ i, (lam i : ℂ) * (t i : ℂ))
        (∑ i, ((x i : ℂ) - (lam i : ℂ) / 2) * (2 * (t i : ℂ))) v).symm.trans
          (congrArg (fun c : ℂ ↦ c • v) hsum)))

end ClassicalFPP.SectionFive
