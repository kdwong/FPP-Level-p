import ClassicalFPP.SectionFourCentralCompactProductRestriction
import ClassicalFPP.SectionFourCentralZeroExteriorCharacters
import ClassicalFPP.SectionFourCentralExteriorRational
import ClassicalFPP.OrdinaryFineTensorCharacter
import ClassicalFPP.CompactTypeEquivOccurrence

/-! The residual sign character of the same occurring fine representation. -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance (n : ℕ) : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

private theorem compactExterior_embedding_positive {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (delta : CompactType (compactSymplecticCoordinateAlgebra r))
    (hdelta : (originalNativeCompactWeightData r).IsHighestWeight delta
      (originalNativeCompactWeight r
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    letI := delta.action
    letI := centralNativeCompactExterior r k
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
      (Fin delta.dim → ℂ) (⋀[ℂ]^k (Fin r → ℂ)), Function.Injective f := by
  cases r with
  | zero => omega
  | succ r => exact original_compact_exterior_rational_embedding hk delta hdelta

variable {n s j b : ℕ} (mu : Fin n → ℤ) (hs : 2 * s ≤ n)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
local notation "c" => signedContent mu
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "m" => (nonzeroContentIndexSet c).card
local notation "c₁" => c ∘ (e).symm ∘ Sum.inl
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "Phi" => zeroContentProductComplexHopfEquiv c
local notation "A" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "L" => centralOriginalCommonLeviComplexRestriction s hs mu
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu

include hlen hform

/-- One subset of exactly j actual ordinary lines gives the residual
character on the entire prescribed fine representation. The subset is
chosen before the compact point. No second fine representation is chosen. -/
theorem centralFine_residual_signs
    {t : Type} [LieRing t] [LieAlgebra ℂ t]
    (P : GKCoordinates (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu) t) [P.Presentation]
    (gamma : Representations.{0} P) (weight : Module.Dual ℂ t)
    (hgamma : OrdinaryInduction.IsFineAt gamma weight)
    (theta : LeviCompactType A)
    (tau : CompactType (compactLeviCoordinateAlgebra m (c₁)))
    (sigma : CompactType (compactLeviCoordinateAlgebra r (c₂)))
    (F : ((Fin tau.dim → ℂ) ⊗[ℂ] (Fin sigma.dim → ℂ)) →ₗ[ℂ] (Fin theta.dim → ℂ))
    (hF : Function.Bijective F)
    (hFco : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor tau.action sigma.action (Phi).symm.toBialgHom).coact =
        theta.action.coact.comp F)
    (hsigma : (originalNativeCompactWeightData r).IsHighestWeight
      (zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) sigma)
      (originalNativeCompactWeight r
        (fun i ↦ ((if i.val < j then 1 else 0 : ℤ) : ℂ))))
    (hr : 0 < r)
    (f : gamma.V →ₗ[ℂ] (Fin theta.dim → ℂ)) (hf : f ≠ 0)
    (hocc : (corestrictRationalComodule (L).toCoalgHom theta.action).coact.comp f =
      (f.rTensor T).comp gamma.coact) :
    ∃ S : Finset (centralOrdinaryLineIndices (n := n) s), S.card = j ∧
      ∀ p : T →ₐ[ℂ] ℂ,
        (∀ q : Fin (n - s), q.val < s →
          (centralOrdinaryComplexFiberCoefficient s hs q).map
            (p.comp (rho).toAlgHom) = 1) →
        ∀ v : gamma.V, atPoint p gamma.coaction v =
          p ((rho) (centralOrdinarySubsetSign s hs S : O)) • v := by
  let U := Fin tau.dim → ℂ
  let V := Fin sigma.dim → ℂ
  let W := ⋀[ℂ]^j (Fin r → ℂ)
  let dz := zeroGradeCompactType (c₂) (zeroContentProductAxes_zero_grading c) sigma
  have hj : j ≤ r := by
    have hc := (central_normal_zero_fibre_counts mu hlen hform).2.2
    omega
  let de := centralNativeCompactExterior r j
  obtain ⟨g₀, hg₀⟩ := compactExterior_embedding_positive hr hj dz hsigma
  have hdz : dz.Occurs de := by
    letI := dz.action
    letI := de
    refine ⟨g₀, ?_⟩
    intro hz
    letI : Nontrivial (Fin dz.dim → ℂ) := dz.simple.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin dz.dim → ℂ)
    apply hv
    apply hg₀
    exact (LinearMap.congr_fun hz v).trans (map_zero g₀).symm
  let ds : RationalRepresentation (compactLeviCoordinateAlgebra r (c₂)) W :=
    corestrictRationalComodule
      (zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)).symm.toBialgHom.toCoalgHom de
  have hsig : sigma.Occurs ds :=
    (compactType_occurs_equiv_inverse
      («A» := compactLeviCoordinateAlgebra r (c₂)) («B» := compactSymplecticCoordinateAlgebra r)
      (zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)) sigma de).mp hdz
  letI := sigma.action
  letI := ds
  obtain ⟨g, hg_nonzero⟩ := hsig
  have hg := simple_hom_injective sigma.action ds sigma.simple.2 g hg_nonzero
  let dU : TauCeti.Comodule ℂ T U := corestrictRationalComodule (centralNonzeroCompactRestriction mu hs).toCoalgHom tau.action
  let dV : TauCeti.Comodule ℂ T V := corestrictRationalComodule
    (centralZeroFactorCompactRestriction mu s hs).toCoalgHom sigma.action
  let dW : TauCeti.Comodule ℂ T W := corestrictRationalComodule (centralZeroCompactRestriction s hs mu).toCoalgHom
    (centralNativeCompactExterior r j)
  let dTheta : TauCeti.Comodule ℂ T (Fin theta.dim → ℂ) := corestrictRationalComodule (L).toCoalgHom theta.action
  let dProd : TauCeti.Comodule ℂ A (U ⊗[ℂ] V) := transportedProductRationalTensor tau.action sigma.action (Phi).symm.toBialgHom
  letI := tau.action
  letI := sigma.action
  letI := theta.action
  letI := dProd
  let F₀ : Hom ℂ A (U ⊗[ℂ] V) (Fin theta.dim → ℂ) := ⟨F, hFco⟩
  letI := corestrictRationalComodule (L).toCoalgHom dProd
  letI := dTheta
  let F₁ := corestrictHom (L).toCoalgHom F₀
  have hF₁ := F₁.map_coact
  change (F.rTensor T).comp (corestrictRationalComodule (L).toCoalgHom dProd).coact =
    dTheta.coact.comp F at hF₁
  rw [centralCompactProduct_corestriction mu s hs tau sigma] at hF₁
  letI := gamma.coaction
  letI := dU
  letI := dV
  letI := dW
  letI := dTheta
  let dUV := tensor ℂ T U V
  letI := dUV
  let FT : Hom ℂ T (U ⊗[ℂ] V) (Fin theta.dim → ℂ) := ⟨F, hF₁⟩
  let FI := inverseRationalHom dUV dTheta FT hF
  let fo : Hom ℂ T gamma.V (Fin theta.dim → ℂ) := ⟨f, hocc.symm⟩
  let dWR := corestrictRationalComodule (centralZeroFactorCompactRestriction mu s hs).toCoalgHom ds
  letI := dWR
  let gR := corestrictHom (centralZeroFactorCompactRestriction mu s hs).toCoalgHom g
  have hG := gR.map_coact
  change (g.toLinearMap.rTensor T).comp dV.coact =
    (corestrictRationalComodule (centralZeroFactorCompactRestriction mu s hs).toCoalgHom ds).coact.comp
      g.toLinearMap at hG
  rw [centralZeroFactor_inverse_corestriction mu s hs de] at hG
  letI := dW
  let gT : Hom ℂ T V W := ⟨g.toLinearMap, hG⟩
  let dUW := tensor ℂ T U W
  letI := dUW
  let q := Hom.tensorMap (Hom.id ℂ T U) gT
  let a : Hom ℂ T gamma.V (U ⊗[ℂ] W) := q.comp (FI.comp fo)
  have hq : Function.Injective q :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := U) g.toLinearMap hg
  have hFI : Function.Injective FI := (LinearEquiv.ofBijective F hF).symm.injective
  have ha : a.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    apply hFI
    apply hq
    have hzv := LinearMap.congr_fun hz v
    change q (FI (f v)) = 0 at hzv
    simpa only [LinearMap.zero_apply, map_zero] using hzv
  obtain ⟨S, hS⟩ := OrdinaryInduction.fine_tensor_residual_character gamma weight hgamma dU dW
    ((Pi.basisFun ℂ (Fin r)).exteriorPower j)
    (fun S ↦ centralZeroSubsetCharacter mu hlen hform hs S.val)
    (centralZeroExterior_coact_basis mu hlen hform hs j) a.toLinearMap ha a.map_coact
  refine ⟨centralZeroLineSubset mu hlen hform S.val,
    (centralZeroLineSubset_card mu hlen hform S.val).trans S.property, fun p hp v ↦ ?_⟩
  have hsign := hS p (fun u ↦ centralNonzeroCompactRestriction_atPoint mu hs hlen hform
    tau.action p hp u) v
  rw [centralZeroSubsetCharacter_eq_ordinary] at hsign
  exact hsign

end ClassicalFPP.SectionFour
