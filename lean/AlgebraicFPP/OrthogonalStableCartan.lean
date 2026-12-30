import AlgebraicFPP.CompactAdjoint
import ClassicalFPP.SectionSixRealCompactCartan

/-! Stability of the full Cartan subalgebra containing the
standard compact Cartan of an orthogonal group. -/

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
  {P : CartanPair A g}

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "σ" => complexificationConjugation g
local notation "adj" => complexEnvelopingAdjoint g
local notation "θ" => complexificationLieEquiv P.theta


namespace SectionSix
open private ClassicalFPP.BottomLayerCartan.thetaCartan_coe from ClassicalFPP.LeviChamberHalfSum

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

include C in
private theorem stable_centralizer {I J : Type} (q : D.h ≃ₗ[ℂ] (I → ℂ)) (r : (I → ℝ) → g)
    (hr : ∀ t : I → ℝ, (((q.symm (fun p ↦ (t p : ℂ))) : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] r t)
    (d : J → 𝔤) (hd : ∀ t, ∃ H : D.h, ((H : P.k) : 𝔤) = d t)
    (hc : Q.C.h = lieFamilyCentralizer d) : P.StableCartan Q.C := by
  have hσ (T : D.h) : σ ((T : P.k) : 𝔤) ∈ Q.C.h := by
    let u := q T
    let x := q.symm (fun p ↦ ((u p).re : ℂ))
    let y := q.symm (fun p ↦ ((u p).im : ℂ))
    have he : T = x + Complex.I • y := by
      apply q.injective
      simp only [x,y,map_add,map_smul,LinearEquiv.apply_symm_apply]
      funext p
      simpa only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using
        (Complex.re_add_im (q T p)).symm
    have hconj (t : I → ℝ) : σ (((q.symm (fun p ↦ (t p : ℂ))) : P.k) : 𝔤) =
        -(((q.symm (fun p ↦ (t p : ℂ))) : P.k) : 𝔤) := by
      rw [hr,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
    have hx : σ ((x : P.k) : 𝔤) = -((x : P.k) : 𝔤) := hconj (fun p ↦ (u p).re)
    have hy : σ ((y : P.k) : 𝔤) = -((y : P.k) : 𝔤) := hconj (fun p ↦ (u p).im)
    have hx' : ((x : P.k) : 𝔤) ∈ Q.C.h := C.include_eq x ▸ (C.includeCompact x).property
    have hy' : ((y : P.k) : 𝔤) ∈ Q.C.h := C.include_eq y ▸ (C.includeCompact y).property
    rw [he]
    change σ (((x : P.k) : 𝔤) + Complex.I • ((y : P.k) : 𝔤)) ∈ Q.C.h
    rw [map_add,complexificationConjugation_smul,hx,hy]
    exact Q.C.h.add_mem (Q.C.h.neg_mem hx') (Q.C.h.smul_mem _ (Q.C.h.neg_mem hy'))
  intro T
  have hT : σ T.val ∈ Q.C.h := by
    apply hc.ge
    change ∀ t, ⁅d t, σ T.val⁆ = 0
    intro t
    obtain ⟨H,hH⟩ := hd t
    rw [← hH]
    apply (show Function.Involutive (complexificationConjugation g)
      from complexificationConjugation_involutive g).injective
    rw [LieHom.map_lie,complexificationConjugation_involutive,map_zero]
    let Y : Q.C.h := ⟨_,hσ H⟩
    exact congrArg Subtype.val (show ⁅Y,T⁆ = 0 from LieModule.IsTrivial.trivial Y T)
  apply Q.C.h.neg_mem
  let W : Q.C.h := ⟨_,hT⟩
  change θ W.val ∈ Q.C.h
  rw [← ClassicalFPP.BottomLayerCartan.thetaCartan_coe C W]
  exact (C.thetaCartan W).property

section
variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P₀ : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P₀.theta = signatureRealCartan E I F K)
  (D₀ : CompactWeightData P₀) (Q₀ : ProperThetaStableParabolic P₀ B)
  (C₀ : BottomLayerCartan D₀ Q₀)
  (hD : D₀.h = signatureStandardCompactCartan E I F K P₀)

include C₀ hD hθ in
theorem signature_stableCartan : P₀.StableCartan Q₀.C := by
  refine stable_centralizer C₀ (signatureChosenCompactCartanEquiv E I F K P₀ D₀ hθ hD)
    (fun t : I ⊕ K → ℝ ↦ signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)))
    (signature_compact_real_coordinates_ambient E I F K P₀ hθ D₀ hD)
    (signatureAmbientCompactDiagonal E I F K P₀ hθ) ?_
    (signature_bottomLayer_fullCartan_eq E I F K P₀ hθ D₀ Q₀ C₀ hD)
  intro t
  exact ⟨⟨signatureCompactDiagonalMap P₀ hθ t, by
    rw [hD]
    exact signatureCompactDiagonal_mem_standardCartan E I F K P₀ hθ t⟩,rfl⟩
end

end SectionSix
end ClassicalFPP
