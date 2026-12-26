import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.ProductRationalHighestWeights
import ClassicalFPP.SectionFourRationalProductTangent

/-! Compact weights of a residual factor of an algebraic Levi product. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {r : D.h →ₗ[ℂ] D₁.h} {σ : CompactType A₂}

abbrev leftProjection (Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) :=
  coordinateTangentMap (Φ.symm.toBialgHom.comp (productCoordinateInl A₁ A₂))

abbrev rightProjection (Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) :=
  coordinateTangentMap (Φ.symm.toBialgHom.comp (productCoordinateInr A₁ A₂))

/-- The residual projection of the compact Cartan and of the positive
root spaces, and a single highest vector on the exterior factor. -/
structure ProductCartan (C : BottomLayerCartan D Q) (D₁ : CompactWeightData P₁)
    (Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) (r : D.h →ₗ[ℂ] D₁.h)
    (σ : CompactType A₂) (ξ : Dual ℂ D.h) where
  cartan : ∀ T, leftProjection Φ (C.tangent T) = (compactTangentEquiv P₁).symm (r T).val
  positive : ∀ Y : AlgebraicGroupLieAlgebra ℂ B, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
    ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
      leftProjection Φ Y = (compactTangentEquiv P₁).symm y.val
  v : Fin σ.dim → ℂ
  nonzero : v ≠ 0
  diagonal : ∀ T, (letI := σ.action; coactComponent
    (tangentFunctional _ (rightProjection Φ (C.tangent T))) v) = ξ T • v
  upper : ∀ Y : AlgebraicGroupLieAlgebra ℂ B, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
    (letI := σ.action; coactComponent (tangentFunctional _ (rightProjection Φ Y)) v) = 0

namespace ProductCartan
variable {ξ : Dual ℂ D.h} (S : ProductCartan C D₁ Φ r σ ξ)

include S in
theorem tensor_highest {τ : CompactType A₁} {ν : Dual ℂ D₁.h}
    (h : D₁.IsHighestWeight τ ν)
    (T : CompactType (A₁ ⊗[ℝ] A₂)) (hT : IsRationalProductCompactType τ σ T) :
    C.IsLeviHighestWeight (productLeviCompactType Φ T) (ν.comp r + ξ) := by
  obtain ⟨f, hf⟩ := hT
  let _ := productRationalTensor τ.action σ.action
  let _ := T.action
  let _ := transportedProductRationalTensor τ.action σ.action Φ.symm.toBialgHom
  let _ := corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom T.action
  let F := f.toLinearMap
  have hF : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action Φ.symm.toBialgHom).coact =
      (productLeviCompactType Φ T).action.coact.comp F :=
    (corestrictHom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (D := B)
      Φ.symm.toBialgHom.toCoalgHom f).map_coact
  obtain ⟨x, hx, hc, hp⟩ := (isHighestWeight_iff_compactRationalLieAction D₁ τ ν).mp h
  have he (Y : AlgebraicGroupLieAlgebra ℂ B) :
      (letI := (productLeviCompactType Φ T).action
       coactComponent (tangentFunctional _ Y) (F (x ⊗ₜ[ℂ] S.v))) =
      F (((letI := τ.action; coactComponent (tangentFunctional _ (leftProjection Φ Y)) x) ⊗ₜ[ℂ] S.v) +
        x ⊗ₜ[ℂ] (letI := σ.action; coactComponent (tangentFunctional _ (rightProjection Φ Y)) S.v)) := by
    exact (rationalLinearMap_tangent (transportedProductRationalTensor τ.action σ.action Φ.symm.toBialgHom)
      (productLeviCompactType Φ T).action F hF Y (x ⊗ₜ[ℂ] S.v)).trans
      (congrArg F (transportedProductRationalTensor_tangent τ.action σ.action
        Φ.symm.toBialgHom Y x S.v))
  refine ⟨F (x ⊗ₜ[ℂ] S.v), ?_, ?_, ?_⟩
  · intro hz
    have hn : x ⊗ₜ[ℂ] S.v = 0 := hf.1 (hz.trans (map_zero F).symm)
    obtain ⟨i, hi⟩ : ∃ i, S.v i ≠ 0 := by
      by_contra! h0
      exact S.nonzero (funext h0)
    have h0 := congrArg (LinearMap.tensorComponent (LinearMap.proj i)) hn
    rw [LinearMap.tensorComponent_tmul, map_zero] at h0
    exact smul_ne_zero hi hx h0
  · intro H
    change (letI := (productLeviCompactType Φ T).action
            coactComponent (tangentFunctional _ (C.tangent H)) (F (x ⊗ₜ[ℂ] S.v))) =
      (ν (r H) + ξ H) • F (x ⊗ₜ[ℂ] S.v)
    have h₁ : (letI := τ.action; coactComponent
        (tangentFunctional _ (leftProjection Φ (C.tangent H))) x) = ν (r H) • x := by
      rw [S.cartan]
      exact hc _
    rw [he, h₁, S.diagonal, ← map_smul, add_smul]
    apply congrArg F
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · intro Y hY
    obtain ⟨y, hy⟩ := S.positive Y hY
    have h₁ : (letI := τ.action; coactComponent (tangentFunctional _ (leftProjection Φ Y)) x) = 0 := by
      rw [hy]
      exact hp y
    change (letI := (productLeviCompactType Φ T).action
            coactComponent (tangentFunctional _ Y) (F (x ⊗ₜ[ℂ] S.v))) = 0
    rw [he, h₁, S.upper Y hY, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

end ProductCartan
end ClassicalFPP.SectionSix
