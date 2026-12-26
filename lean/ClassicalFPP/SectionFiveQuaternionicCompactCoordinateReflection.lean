import ClassicalFPP.SectionFiveQuaternionicCompactCorootFactors
import ClassicalFPP.SectionFiveMinusculeHermitianReflection
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates

/-! Reflection invariance of the coordinate form on the original compact Cartan. -/

noncomputable section

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "C" => originalQuaternionicCompactCartanEquiv p q
local notation "W" => originalQuaternionicCompactWeightEquiv p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

private theorem compactBasis_inl (i : Fin p) :
    C (originalQuaternionicCompactCartanBasis p q (.inl i)) =
      (((Pi.basisFun ℂ (Fin p)).map (minusculeCartanEquiv (I := Fin p)).symm) i, 0) := by
  simp [originalQuaternionicCompactCartanBasis,
    originalQuaternionicCompactCartanCoordinates, Module.Basis.prod_apply]
  exact (C).apply_symm_apply _

private theorem compactBasis_inr (i : Fin q) :
    C (originalQuaternionicCompactCartanBasis p q (.inr i)) =
      (0, ((Pi.basisFun ℂ (Fin q)).map (minusculeCartanEquiv (I := Fin q)).symm) i) := by
  simp [originalQuaternionicCompactCartanBasis,
    originalQuaternionicCompactCartanCoordinates, Module.Basis.prod_apply]
  exact (C).apply_symm_apply _

theorem originalQuaternionicCompactWeightCoordinates_inl
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) (i : Fin p) :
    originalQuaternionicCompactWeightCoordinates p q (W (α, β)) (.inl i) =
      (minusculeFullWeightBasis (I := Fin p)).repr α i := by
  change W (α, β) (originalQuaternionicCompactCartanBasis p q (.inl i)) = _
  rw [originalQuaternionicCompactWeightEquiv_apply, compactBasis_inl]
  simp only [map_zero, add_zero]
  exact (Module.Basis.dualBasis_repr
    ((Pi.basisFun ℂ (Fin p)).map (minusculeCartanEquiv (I := Fin p)).symm)
    α i).symm

theorem originalQuaternionicCompactWeightCoordinates_inr
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) (i : Fin q) :
    originalQuaternionicCompactWeightCoordinates p q (W (α, β)) (.inr i) =
      (minusculeFullWeightBasis (I := Fin q)).repr β i := by
  change W (α, β) (originalQuaternionicCompactCartanBasis p q (.inr i)) = _
  rw [originalQuaternionicCompactWeightEquiv_apply, compactBasis_inr]
  simp only [map_zero, zero_add]
  exact (Module.Basis.dualBasis_repr
    ((Pi.basisFun ℂ (Fin q)).map (minusculeCartanEquiv (I := Fin q)).symm)
    β i).symm

theorem originalQuaternionicCompactCoordinateForm_factors
    (α χ : Module.Dual ℂ H) (β δ : Module.Dual ℂ J) :
    originalQuaternionicCompactCoordinateForm p q (W (α, β)) (W (χ, δ)) =
      minusculeCoordinateHermitianForm α χ + minusculeCoordinateHermitianForm β δ := by
  rw [originalQuaternionicCompactCoordinateForm_apply]
  simp only [dotProduct, Fintype.sum_sum_type, Complex.add_re,
    Pi.star_apply, Complex.star_def,
    originalQuaternionicCompactWeightCoordinates_inl,
    originalQuaternionicCompactWeightCoordinates_inr,
    minusculeCoordinateHermitianForm,
    SectionFour.symplecticCoordinateHermitianForm]

theorem originalQuaternionicCompactReflection_inl (α : (H).root)
    (χ : Module.Dual ℂ H) (δ : Module.Dual ℂ J) :
    (IsKilling.rootSystem T).reflection
      (originalQuaternionicCompactRootEquiv p q (.inl α)) (W (χ, δ)) =
        W ((IsKilling.rootSystem H).reflection α χ, δ) := by
  let γ := originalQuaternionicCompactRootEquiv p q (.inl α)
  have hc : W (χ, δ) (IsKilling.coroot γ.1) = χ (IsKilling.coroot α.1) := by
    rw [originalQuaternionicCompactWeightEquiv_apply]
    have he := originalQuaternionicCompactCoroot_inl p q α
    change C (IsKilling.coroot γ.1) = (IsKilling.coroot α.1, 0) at he
    rw [he]
    simp
  have ht : (IsKilling.rootSystem T).reflection γ (W (χ, δ)) =
      W (χ, δ) - W (χ, δ) (IsKilling.coroot γ.1) • γ.1.toLinear := by
    exact RootPairing.reflection_apply (IsKilling.rootSystem T) γ (W (χ, δ))
  have hs : (IsKilling.rootSystem H).reflection α χ =
      χ - χ (IsKilling.coroot α.1) • α.1.toLinear := by
    exact RootPairing.reflection_apply (IsKilling.rootSystem H) α χ
  have hr : γ.1.toLinear = W (α.1.toLinear, 0) :=
    originalQuaternionicCompactRootEquiv_inl_toLinear p q α
  let c := χ (IsKilling.coroot α.1)
  calc
    (IsKilling.rootSystem T).reflection γ (W (χ, δ)) =
        W (χ, δ) - W (χ, δ) (IsKilling.coroot γ.1) • γ.1.toLinear := ht
    _ = W (χ, δ) - c • γ.1.toLinear :=
      congrArg (fun a ↦ W (χ, δ) - a • γ.1.toLinear) hc
    _ = W (χ, δ) - c • W (α.1.toLinear, 0) :=
      congrArg (fun a ↦ W (χ, δ) - c • a) hr
    _ = W ((χ, δ) - c • (α.1.toLinear, 0)) := by
      have hm : W (c • (α.1.toLinear, 0)) = c • W (α.1.toLinear, 0) :=
        map_smul W c (α.1.toLinear, 0)
      have hd : W ((χ, δ) - c • (α.1.toLinear, 0)) =
          W (χ, δ) - W (c • (α.1.toLinear, 0)) :=
        map_sub W (χ, δ) (c • (α.1.toLinear, 0))
      exact (congrArg (fun x ↦ W (χ, δ) - x) hm.symm).trans hd.symm
    _ = W (χ - χ (IsKilling.coroot α.1) • α.1.toLinear, δ) := by
      apply congrArg W
      simp [c]
    _ = W ((IsKilling.rootSystem H).reflection α χ, δ) :=
      congrArg (fun x ↦ W (x, δ)) hs.symm

theorem originalQuaternionicCompactReflection_inr (β : (J).root)
    (χ : Module.Dual ℂ H) (δ : Module.Dual ℂ J) :
    (IsKilling.rootSystem T).reflection
      (originalQuaternionicCompactRootEquiv p q (.inr β)) (W (χ, δ)) =
        W (χ, (IsKilling.rootSystem J).reflection β δ) := by
  let γ := originalQuaternionicCompactRootEquiv p q (.inr β)
  have hc : W (χ, δ) (IsKilling.coroot γ.1) = δ (IsKilling.coroot β.1) := by
    rw [originalQuaternionicCompactWeightEquiv_apply]
    have he := originalQuaternionicCompactCoroot_inr p q β
    change C (IsKilling.coroot γ.1) = (0, IsKilling.coroot β.1) at he
    rw [he]
    simp
  have ht : (IsKilling.rootSystem T).reflection γ (W (χ, δ)) =
      W (χ, δ) - W (χ, δ) (IsKilling.coroot γ.1) • γ.1.toLinear := by
    exact RootPairing.reflection_apply (IsKilling.rootSystem T) γ (W (χ, δ))
  have hs : (IsKilling.rootSystem J).reflection β δ =
      δ - δ (IsKilling.coroot β.1) • β.1.toLinear := by
    exact RootPairing.reflection_apply (IsKilling.rootSystem J) β δ
  have hr : γ.1.toLinear = W (0, β.1.toLinear) :=
    originalQuaternionicCompactRootEquiv_inr_toLinear p q β
  let c := δ (IsKilling.coroot β.1)
  calc
    (IsKilling.rootSystem T).reflection γ (W (χ, δ)) =
        W (χ, δ) - W (χ, δ) (IsKilling.coroot γ.1) • γ.1.toLinear := ht
    _ = W (χ, δ) - c • γ.1.toLinear :=
      congrArg (fun a ↦ W (χ, δ) - a • γ.1.toLinear) hc
    _ = W (χ, δ) - c • W (0, β.1.toLinear) :=
      congrArg (fun a ↦ W (χ, δ) - c • a) hr
    _ = W ((χ, δ) - c • (0, β.1.toLinear)) := by
      have hm : W (c • (0, β.1.toLinear)) = c • W (0, β.1.toLinear) :=
        map_smul W c (0, β.1.toLinear)
      have hd : W ((χ, δ) - c • (0, β.1.toLinear)) =
          W (χ, δ) - W (c • (0, β.1.toLinear)) :=
        map_sub W (χ, δ) (c • (0, β.1.toLinear))
      exact (congrArg (fun x ↦ W (χ, δ) - x) hm.symm).trans hd.symm
    _ = W (χ, δ - δ (IsKilling.coroot β.1) • β.1.toLinear) := by
      apply congrArg W
      simp [c]
    _ = W (χ, (IsKilling.rootSystem J).reflection β δ) :=
      congrArg (fun x ↦ W (χ, x)) hs.symm

private theorem compactCoordinateForm_reflection_factors
    (r : (H).root ⊕ (J).root)
    (χ χ' : Module.Dual ℂ H) (δ δ' : Module.Dual ℂ J) :
    originalQuaternionicCompactCoordinateForm p q
      ((IsKilling.rootSystem T).reflection
        (originalQuaternionicCompactRootEquiv p q r) (W (χ, δ)))
      ((IsKilling.rootSystem T).reflection
        (originalQuaternionicCompactRootEquiv p q r) (W (χ', δ'))) =
        originalQuaternionicCompactCoordinateForm p q (W (χ, δ)) (W (χ', δ')) := by
  cases r with
  | inl α =>
    let R := IsKilling.rootSystem H
    let A := originalQuaternionicCompactCoordinateForm p q
    have hχ := originalQuaternionicCompactReflection_inl p q α χ δ
    have hχ' := originalQuaternionicCompactReflection_inl p q α χ' δ'
    calc
      A ((IsKilling.rootSystem T).reflection
          (originalQuaternionicCompactRootEquiv p q (.inl α)) (W (χ, δ)))
          ((IsKilling.rootSystem T).reflection
            (originalQuaternionicCompactRootEquiv p q (.inl α)) (W (χ', δ'))) =
          A (W (R.reflection α χ, δ)) (W (R.reflection α χ', δ')) :=
            congrArg₂ (fun x y ↦ A x y) hχ hχ'
      _ = minusculeCoordinateHermitianForm (R.reflection α χ) (R.reflection α χ') +
          minusculeCoordinateHermitianForm δ δ' :=
            originalQuaternionicCompactCoordinateForm_factors p q _ _ _ _
      _ = minusculeCoordinateHermitianForm χ χ' +
          minusculeCoordinateHermitianForm δ δ' := by
            exact congrArg (fun x ↦ x + minusculeCoordinateHermitianForm δ δ')
              (minusculeCoordinateHermitianForm_reflection α χ χ')
      _ = A (W (χ, δ)) (W (χ', δ')) :=
        (originalQuaternionicCompactCoordinateForm_factors p q _ _ _ _).symm
  | inr β =>
    let R := IsKilling.rootSystem J
    let A := originalQuaternionicCompactCoordinateForm p q
    have hδ := originalQuaternionicCompactReflection_inr p q β χ δ
    have hδ' := originalQuaternionicCompactReflection_inr p q β χ' δ'
    calc
      A ((IsKilling.rootSystem T).reflection
          (originalQuaternionicCompactRootEquiv p q (.inr β)) (W (χ, δ)))
          ((IsKilling.rootSystem T).reflection
            (originalQuaternionicCompactRootEquiv p q (.inr β)) (W (χ', δ'))) =
          A (W (χ, R.reflection β δ)) (W (χ', R.reflection β δ')) :=
            congrArg₂ (fun x y ↦ A x y) hδ hδ'
      _ = minusculeCoordinateHermitianForm χ χ' +
          minusculeCoordinateHermitianForm (R.reflection β δ) (R.reflection β δ') :=
            originalQuaternionicCompactCoordinateForm_factors p q _ _ _ _
      _ = minusculeCoordinateHermitianForm χ χ' +
          minusculeCoordinateHermitianForm δ δ' := by
            exact congrArg (fun x ↦ minusculeCoordinateHermitianForm χ χ' + x)
              (minusculeCoordinateHermitianForm_reflection β δ δ')
      _ = A (W (χ, δ)) (W (χ', δ')) :=
        (originalQuaternionicCompactCoordinateForm_factors p q _ _ _ _).symm

theorem originalQuaternionicCompactCoordinateForm_reflection
    (γ : (T).root) (μ ν : Module.Dual ℂ T) :
    originalQuaternionicCompactCoordinateForm p q
      ((IsKilling.rootSystem T).reflection γ μ)
      ((IsKilling.rootSystem T).reflection γ ν) =
        originalQuaternionicCompactCoordinateForm p q μ ν := by
  let e := originalQuaternionicCompactRootEquiv p q
  let r := e.symm γ
  let m := (W).symm μ
  let n := (W).symm ν
  have hr : e r = γ := e.apply_symm_apply γ
  have hμ : W (m.1, m.2) = μ := (W).apply_symm_apply μ
  have hν : W (n.1, n.2) = ν := (W).apply_symm_apply ν
  let R := IsKilling.rootSystem T
  let A := originalQuaternionicCompactCoordinateForm p q
  have heμ : R.reflection γ μ =
      R.reflection (originalQuaternionicCompactRootEquiv p q r) (W (m.1, m.2)) :=
    congrArg₂ (fun a x ↦ R.reflection a x) hr.symm hμ.symm
  have heν : R.reflection γ ν =
      R.reflection (originalQuaternionicCompactRootEquiv p q r) (W (n.1, n.2)) :=
    congrArg₂ (fun a x ↦ R.reflection a x) hr.symm hν.symm
  calc
    A (R.reflection γ μ) (R.reflection γ ν) =
        A (R.reflection (originalQuaternionicCompactRootEquiv p q r) (W (m.1, m.2)))
          (R.reflection (originalQuaternionicCompactRootEquiv p q r) (W (n.1, n.2))) :=
            congrArg₂ (fun x y ↦ A x y) heμ heν
    _ = A (W (m.1, m.2)) (W (n.1, n.2)) :=
      compactCoordinateForm_reflection_factors p q r m.1 n.1 m.2 n.2
    _ = A μ ν := congrArg₂ (fun x y ↦ A x y) hμ hν

theorem originalQuaternionicCompactCoordinateForm_reflection_formula
    (γ : (T).root) (μ ν : Module.Dual ℂ T) :
    originalQuaternionicCompactCoordinateForm p q
      (μ - μ (IsKilling.coroot γ.1) • γ.1.toLinear)
      (ν - ν (IsKilling.coroot γ.1) • γ.1.toLinear) =
        originalQuaternionicCompactCoordinateForm p q μ ν := by
  have hμ : (IsKilling.rootSystem T).reflection γ μ =
      μ - μ (IsKilling.coroot γ.1) • γ.1.toLinear :=
    RootPairing.reflection_apply (IsKilling.rootSystem T) γ μ
  have hν : (IsKilling.rootSystem T).reflection γ ν =
      ν - ν (IsKilling.coroot γ.1) • γ.1.toLinear :=
    RootPairing.reflection_apply (IsKilling.rootSystem T) γ ν
  exact (congrArg₂ (fun x y ↦ originalQuaternionicCompactCoordinateForm p q x y)
    hμ hν).symm.trans
      (originalQuaternionicCompactCoordinateForm_reflection p q γ μ ν)

end ClassicalFPP.SectionFive
