import ClassicalFPP.SectionSevenTypeDescent
import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.SectionFourRationalProductTangent

/-! Highest weights on a Levi whose compact group is a quotient of
a product. Only tangent vectors in the two factors are used. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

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
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {r : D.h →ₗ[ℂ] D₁.h} {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

/-- A lift of the Cartan and positive directions to the covering
product, with a fixed exterior highest vector. -/
structure CoverCartan (C : BottomLayerCartan D Q) (D₁ : CompactWeightData P₁)
    (φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) (r : D.h →ₗ[ℂ] D₁.h)
    (σ : CompactType A₂) (ξ : Dual ℂ D.h) where
  lift : 𝔨 → 𝔨₀
  lifts : ∀ Y : 𝔨, coordinateTangentMap (A := B) (B := Bprod) φ (lift Y) = Y
  cartan : ∀ T, pr₁ (lift (C.tangent T)) = P₁.compactTangentEquiv (r T).val
  positive : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
    ∃ y : positiveRootSubalgebra D₁.h D₁.positiveElement,
      pr₁ (lift Y) = P₁.compactTangentEquiv y.val
  v : Fin σ.dim → ℂ
  nonzero : v ≠ 0
  diagonal : ∀ T, (letI := σ.action; coactComponent
    (tangentFunctional _ (pr₂ (lift (C.tangent T)))) v) = ξ T • v
  upper : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
    (letI := σ.action; coactComponent (tangentFunctional _ (pr₂ (lift Y))) v) = 0

namespace CoverCartan

variable {ξ : Dual ℂ D.h} (S : CoverCartan C D₁ φ r σ ξ)

include S in
theorem tensor_highest {τ : CompactType A₁} {ν : Dual ℂ D₁.h}
    (h : D₁.IsHighestWeight τ ν) (hi : Function.Injective φ)
    (T : LeviCompactType B) (hT : IsRationalProductCompactType τ σ
      (liftedType φ.toCoalgHom hi T)) :
    C.IsLeviHighestWeight T (ν.comp r + ξ) := by
  let _ := productRationalTensor τ.action σ.action
  let _ := T.action
  let _ := transportedRationalCoaction (C := Bprod) T.action φ
  change ∃ F : TauCeti.Comodule.Hom ℂ (Bprod)
    ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) (Fin T.dim → ℂ), Function.Bijective F at hT
  obtain ⟨f,hf⟩ := hT
  let F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin T.dim → ℂ) := f.toLinearMap
  obtain ⟨x,hx,hc,hp⟩ := h
  have he (Y : 𝔨) :
      coactComponent (tangentFunctional _ Y) (F (x ⊗ₜ[ℂ] S.v)) =
      F (((letI := τ.action; coactComponent (tangentFunctional _ (pr₁ (S.lift Y))) x) ⊗ₜ[ℂ] S.v) +
        x ⊗ₜ[ℂ] (letI := σ.action; coactComponent (tangentFunctional _ (pr₂ (S.lift Y))) S.v)) := by
    have e := transportedRationalCoaction_tangent (C := Bprod) T.action φ (S.lift Y) (F (x ⊗ₜ[ℂ] S.v))
    rw [S.lifts] at e
    rw [← e]
    have hF := rationalLinearMap_tangent (B := Bprod)
      (productRationalTensor (A₁ := A₁) (A₂ := A₂) τ.action σ.action)
      (transportedRationalCoaction (C := Bprod) T.action φ) F f.map_coact (S.lift Y) (x ⊗ₜ[ℂ] S.v)
    rw [hF]
    apply congrArg F
    exact productRationalTensor_tangent (A₁ := A₁) (A₂ := A₂) τ.action σ.action (S.lift Y) x S.v
  refine ⟨F (x ⊗ₜ[ℂ] S.v), ?_, ?_, ?_⟩
  · intro hz
    have hn : x ⊗ₜ[ℂ] S.v = 0 := hf.1 (hz.trans (map_zero F).symm)
    obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℂ S.nonzero
    have h₀ := congrArg (LinearMap.tensorComponent a) hn
    rw [LinearMap.tensorComponent_tmul,ha,one_smul,map_zero] at h₀
    exact hx h₀
  · intro H
    change coactComponent (tangentFunctional _ (C.tangent H)) (F (x ⊗ₜ[ℂ] S.v)) =
      (ν (r H) + ξ H) • F (x ⊗ₜ[ℂ] S.v)
    have h₁ : (letI := τ.action; coactComponent
        (tangentFunctional _ (pr₁ (S.lift (C.tangent H)))) x) = ν (r H) • x := by
      rw [S.cartan]
      exact hc _
    rw [he,h₁,S.diagonal,← map_smul,add_smul]
    apply congrArg F
    simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul]
  intro Y hY
  obtain ⟨y,hy⟩ := S.positive Y hY
  have h₁ : (letI := τ.action; coactComponent (tangentFunctional _ (pr₁ (S.lift Y))) x) = 0 := by
    rw [hy]
    exact hp y
  change coactComponent (tangentFunctional _ Y) (F (x ⊗ₜ[ℂ] S.v)) = 0
  rw [he,h₁,S.upper Y hY,TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,map_zero]

end CoverCartan
end ClassicalFPP.SectionSeven
