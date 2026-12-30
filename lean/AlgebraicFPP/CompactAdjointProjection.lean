import AlgebraicFPP.CompactAdjointRoots
import AlgebraicFPP.HermitianCenter
import ClassicalFPP.SectionSixHermitianCartan

/-! The opposite Harish–Chandra projection and the involution
coming from the compact real form. The negative congruence for a
central element is carried into the positive congruence. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  (P : CartanPair A g)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "σ" => complexificationConjugation g
local notation "adj" => complexEnvelopingAdjoint g
local notation "θ" => complexificationLieEquiv P.theta


namespace CartanPair
variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hC : P.StableCartan C)
local notation "θU" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (complexificationLieEquiv P.theta)
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ C.h.incl
local notation "p" => positiveRootSubalgebra C.h C.positiveElement

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem compactAdjoint_generator (X : 𝔤) :
    θU (adj (ι ℂ X)) = ι ℂ (P.compactAdjoint X) := by
  rw [complexEnvelopingAdjoint_ι,map_neg,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
    compactAdjoint,map_neg]

include hC in
private theorem adjoint_congruence {a : U 𝔤}
    (h : a ∈ Submodule.span ℂ {u : U 𝔤 | ∃ (X : C.negativeNilradical) (b : U 𝔤),
      u = b * ι ℂ (X : 𝔤)}) :
    θU (adj a) ∈ Submodule.span ℂ {u : U 𝔤 | ∃ (X : p) (b : U 𝔤), u = ι ℂ (X : 𝔤) * b} := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,b,rfl⟩ := ha
    rw [complexEnvelopingAdjoint_mul,map_mul,P.compactAdjoint_generator]
    exact Submodule.subset_span ⟨⟨_,P.compactAdjoint_negative C hC x.property⟩,_,rfl⟩
  | zero => rw [complexEnvelopingAdjoint_zero,map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [complexEnvelopingAdjoint_add,map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [complexEnvelopingAdjoint_smul,map_smul]
    exact Submodule.smul_mem _ _ hx

include hC in
private theorem adjoint_cartan_evaluation (Λ : C.DominantRealParameter) (a : U C.h) :
    let ev := cartanEnvelopingEvaluation (Λ.val.val + C.rho)
    ∃ b : U C.h, θU (adj (inc a)) = inc b ∧ ev b = conj (ev a) := by
  intro ev
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» X =>
    refine ⟨ι ℂ (P.adjointCartan C hC X),?_,?_⟩
    · rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
        P.compactAdjoint_generator]
      rfl
    dsimp only [ev]
    rw [cartanEnvelopingEvaluation_ι,cartanEnvelopingEvaluation_ι,
      LinearMap.add_apply,LinearMap.add_apply,map_add,
      P.adjointCartan_weight C hC Λ.val.val Λ.val.property,P.adjointCartan_rho C hC]
  | algebraMap c =>
    refine ⟨algebraMap ℂ (U C.h) (conj c),?_,?_⟩
    · rw [AlgHom.commutes,complexEnvelopingAdjoint_algebraMap,AlgEquiv.commutes,AlgHom.commutes]
    rw [ev.commutes,ev.commutes,Algebra.algebraMap_self,RingHom.id_apply,RingHom.id_apply]
  | add a b ha hb =>
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev'⟩ := hb
    exact ⟨u+v,by rw [map_add,complexEnvelopingAdjoint_add,map_add,hu,hv,map_add],
      by rw [map_add,eu,ev',map_add,map_add]⟩
  | mul a b ha hb =>
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev'⟩ := hb
    exact ⟨v*u,by rw [map_mul,complexEnvelopingAdjoint_mul,map_mul,hu,hv,map_mul],
      by rw [map_mul,eu,ev',map_mul,map_mul,mul_comm]⟩

include hC in
/-- A real infinitesimal character intertwines the compact
adjoint on the centre with complex conjugation. -/
theorem compactAdjoint_character (Λ : C.DominantRealParameter) (z : C.Center) :
    Λ.centralCharacter (envelopingCenterMapOfLieEquiv (θ) (centralAdjoint z)) =
      conj (Λ.centralCharacter z) := by
  obtain ⟨b,hb,he⟩ := P.adjoint_cartan_evaluation C hC Λ (C.oppositeProjection z)
  have h := P.adjoint_congruence C hC (C.oppositeProjection_negative_congruence z)
  rw [sub_eq_add_neg,complexEnvelopingAdjoint_add,complexEnvelopingAdjoint_neg,map_add,
    map_neg,hb,← sub_eq_add_neg] at h
  let w := envelopingCenterMapOfLieEquiv (θ) (centralAdjoint z)
  have hw : C.oppositeProjection w = b := C.oppositeProjection_eq_of_positive_congruence w b h
  change cartanEnvelopingEvaluation (Λ.val.val + C.rho) (C.oppositeProjection w) = _
  rw [hw]
  exact he

end CartanPair
end ClassicalFPP
