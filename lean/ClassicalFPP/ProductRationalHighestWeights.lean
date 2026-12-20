import ClassicalFPP.ProductRationalTensorDifferential

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}

/-- The original highest-weight condition uses the differentiated rational
action on the original compact Lie algebra. -/
theorem isHighestWeight_iff_compactRationalLieAction (D : CompactWeightData P)
    (τ : CompactType A₁) (μ : Module.Dual ℂ D.h) :
    D.IsHighestWeight τ μ ↔ ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
      (∀ T : D.h, compactRationalLieAction P τ.action T.val v = μ T • v) ∧
      ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
        compactRationalLieAction P τ.action Y.val v = 0 := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Highest weights of a rational compact type realized as an external
tensor product are precisely the pairs of factor highest weights. -/
theorem isHighestWeight_productRationalTensor_iff
    (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) (τ : CompactType (A₁ ⊗[ℝ] A₂))
    (F : letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ))
    (hF : Function.Bijective F)
    (μ : Module.Dual ℂ D₁.h) (ν : Module.Dual ℂ D₂.h) :
    (productCompactWeightData D₁ D₂ ha hb).IsHighestWeight τ
      (productCompactWeightEquiv P Q D₁.h D₂.h (μ, ν)) ↔
      D₁.IsHighestWeight τ₁ μ ∧ D₂.IsHighestWeight τ₂ ν := by
  let _ := τ₁.action
  let _ := τ₂.action
  let _ := τ.action
  let _ := productRationalTensor τ₁.action τ₂.action
  let : Nontrivial (Fin τ₁.dim → ℂ) := τ₁.simple.1
  let : Nontrivial (Fin τ₂.dim → ℂ) := τ₂.simple.1
  let a₁ := compactRationalLieAction P τ₁.action
  let a₂ := compactRationalLieAction Q τ₂.action
  have hn (Y : (productCartanPair P Q).k)
      (z : (Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) :
      compactRationalLieAction (productCartanPair P Q) τ.action Y (F z) =
        F (productCompactTensorOperator P Q a₁.toLinearMap a₂.toLinearMap Y z) := by
    have hd := differential_natural (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      ((compactTangentEquiv (productCartanPair P Q)).symm Y) F z
    change compactRationalLieAction (productCartanPair P Q) τ.action Y (F z) =
      F (compactRationalLieAction (productCartanPair P Q)
        (productRationalTensor τ₁.action τ₂.action) Y z) at hd
    have hop := productRationalTensor_differential P Q τ₁.action τ₂.action Y
    rw [hop] at hd
    exact hd
  have ht := exists_productCompactHighestWeightWitness_iff
    (U := Fin τ₁.dim → ℂ) (V := Fin τ₂.dim → ℂ) P Q D₁.h D₂.h
    D₁.positiveElement D₂.positiveElement a₁.toLinearMap a₂.toLinearMap μ ν
  simp only [isHighestWeight_iff_compactRationalLieAction]
  refine Iff.trans ?_ ht
  constructor
  · rintro ⟨w, hw, hT, hN⟩
    obtain ⟨z, rfl⟩ := hF.2 w
    refine ⟨z, ?_, fun T => ?_, fun Y => ?_⟩
    · intro hz
      exact hw ((congrArg F hz).trans (map_zero F))
    · apply hF.1
      exact (hn T.val z).symm.trans ((hT T).trans (map_smul F _ _).symm)
    · apply hF.1
      exact (hn Y.val z).symm.trans ((hN Y).trans (map_zero F).symm)
  · rintro ⟨z, hz, hT, hN⟩
    refine ⟨F z, ?_, fun T => ?_, fun Y => ?_⟩
    · intro hw
      exact hz (hF.1 (hw.trans (map_zero F).symm))
    · exact (hn T.val z).trans ((congrArg F (hT T)).trans (map_smul F _ _))
    · exact (hn Y.val z).trans ((congrArg F (hN Y)).trans (map_zero F))

end ClassicalFPP
