import ClassicalFPP.CompactLeviOppositeVolume
import ClassicalFPP.CompactLeviUntwistedCycles
import ClassicalFPP.CompactOppositeShapiroTensor

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.LieCochain ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "H" => Q.compactLeviTangent hC
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "N" => Q.compactOppositeNilradical
local notation "C" => P.k.comap Q.u.incl
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "jN" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inr ℂ (C) (N))

/-- The nilradical inclusion in the actual relative quotient is exactly
the opposite summand of the established compact Levi decomposition. -/
theorem compactOppositeNilradical_quotient_inclusion :
    (H).toSubmodule.mkQ.comp ((J).incl.toLinearMap.comp (N).incl.toLinearMap) = (jN) := by
  ext x
  change (H).toSubmodule.mkQ (x.val.val : P.k) = Q.compactLeviQuotientSplit hC (0, x)
  simp only [compactLeviQuotientSplit_apply, map_zero, zero_add]

/-- The actual exterior inclusions agree with the opposite-summand exterior map. -/
theorem compactOppositeNilradical_quotient_exterior (n : ℕ) (w : ⋀[ℂ]^n (N)) :
    exteriorPower.map n (H).toSubmodule.mkQ
      (exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (N).incl.toLinearMap w)) =
      exteriorPower.map n (jN) w := by
  calc
    _ = exteriorPower.map n
        (((H).toSubmodule.mkQ.comp (J).incl.toLinearMap).comp (N).incl.toLinearMap) w := by
      simp only [exteriorPower.map_comp, LinearMap.comp_apply]
    _ = _ := congrArg (fun f ↦ exteriorPower.map n f w)
      (Q.compactOppositeNilradical_quotient_inclusion hC)

/-- Passage to the relative quotient retains the original coefficient. -/
theorem compactOppositeNilradical_quotient_chain
    {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (w : ⋀[ℂ]^n (N)) (v : V) :
    quotientChainMap (H).toSubmodule n
      (exteriorPower.map n (J).incl.toLinearMap
        (exteriorPower.map n (N).incl.toLinearMap w) ⊗ₜ[ℂ] v) =
      exteriorPower.map n (jN) w ⊗ₜ[ℂ] v := by
  rw [quotientChainMap, LinearMap.rTensor_tmul,
    Q.compactOppositeNilradical_quotient_exterior hC]

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
  (ε : Module.Dual ℂ
    (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC))) ≃ₗ[ℂ] ℂ)

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "tr" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral (H) (MP) (HP)
  (hM) (hi) hB (hinc) (hder) (hH) (CompactHecke.localUnit D hD (Singleton.singleton i₀))
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀) P.trace_ad_k
local notation "uY" => Q.compactLeviDeterminantUntwist hC hB (tr) Y ε
local notation "CF" => compactPairRelativeCoefficientFunctor (H) (MP) (HP) (hM) (hi) hB
local notation "aY" => CategoryTheory.Functor.mapIso (CF) (uY)
local notation "K" => compactPairRelativeChainComplex (H) (MP) (HP) (hM) (hi) hB Y
local notation "L" => relativePairCochainComplex (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) Y (hH)

private theorem untwistedContractionDegree : Q.degree + Q.degree = Module.finrank ℂ (W) :=
  (Q.finrank_compactLeviQuotient_sum hC).symm

local notation "eY" => compactRelativeDualityTerm (H) (MP) (HP) (hM) (hi) hB (hinc) (hder)
  (hH) Y (tr) D hD i₀ h₀ (Q.untwistedContractionDegree hC)
local notation "cW" => quotientAdjointComodule (H) (MP) (HP) (hi) hB
local notation "cD" => determinantCoefficientComodule (cW) Y.coaction hB (Module.finrank ℂ (W))

/-- Inverse determinant untwisting uses precisely the inverse image of one
under the prescribed determinant coordinate. -/
theorem compactLeviDeterminantUntwist_inv_apply (y : Y.V) :
    linearMap (uY).inv y = ε.symm 1 ⊗ₜ[ℂ] y := by
  have hh := Q.compactLeviDeterminantUntwist_hom_tmul hC hB (tr) Y ε (ε.symm 1) y
  rw [ε.apply_symm_apply, one_smul] at hh
  have he := LinearMap.congr_fun (congrArg linearMap (uY).hom_inv_id) (ε.symm 1 ⊗ₜ[ℂ] y)
  change linearMap (uY).inv (linearMap (uY).hom (ε.symm 1 ⊗ₜ[ℂ] y)) = _ at he
  exact (congrArg (linearMap (uY).inv) hh.symm).trans he

/-- The actual untwisted complementary term is contraction of the normalized
algebraic average of the inverse-untwisted absolute representative. -/
theorem compactLeviUntwistedDualityTerm_projection
    (z : Chains P.k Y.V Q.degree) (v : Fin Q.degree → P.k) :
    letI := rationalChainComodule (cW) (cD) Q.degree
    ((eY) ((aY).inv.f Q.degree
      (compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y Q.degree z))).val v =
      determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (CompactHecke.averageAtTrivial D hD i₀
          (quotientChainMap (H).toSubmodule Q.degree
            (exteriorChainMap LinearMap.id (linearMap (uY).inv) Q.degree z)))
        ((H).toSubmodule.mkQ ∘ v) := by
  letI := rationalChainComodule (cW) (cD) Q.degree
  have hp := compactPairRelativeCoefficientChainMap_projection (H) (MP) (HP) (hM) (hi) hB
    (uY).inv Q.degree z
  exact (congrArg (fun x ↦ ((eY) x).val v) hp).trans
    (compactRelativeDualityTerm_projection (H) (MP) (HP) (hM) (hi) hB (hinc) (hder)
      (hH) Y (tr) D hD i₀ h₀ (by rw [Q.finrank_compactLeviQuotient_sum hC])
      (exteriorChainMap LinearMap.id (linearMap (uY).inv) Q.degree z) v)

/-- On the actual nilradical representative, the same complementary term
retains the original coefficient and the prescribed determinant volume.
The normalized algebraic average is retained. -/
theorem compactLeviUntwistedDualityTerm_nilradical
    (w : ⋀[ℂ]^Q.degree (N)) (y : Y.V) (v : Fin Q.degree → P.k) :
    letI := rationalChainComodule (cW) (cD) Q.degree
    ((eY) ((aY).inv.f Q.degree
      (compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y Q.degree
        (exteriorPower.map Q.degree (J).incl.toLinearMap
          (exteriorPower.map Q.degree (N).incl.toLinearMap w) ⊗ₜ[ℂ] y)))).val v =
      determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (CompactHecke.averageAtTrivial D hD i₀
          (exteriorPower.map Q.degree (jN) w ⊗ₜ[ℂ] (ε.symm 1 ⊗ₜ[ℂ] y)))
        ((H).toSubmodule.mkQ ∘ v) := by
  letI := rationalChainComodule (cW) (cD) Q.degree
  have he := Q.compactLeviUntwistedDualityTerm_projection hC hB D hD i₀ h₀ Y ε
    (exteriorPower.map Q.degree (J).incl.toLinearMap
      (exteriorPower.map Q.degree (N).incl.toLinearMap w) ⊗ₜ[ℂ] y) v
  simpa only [exteriorChainMap, TensorProduct.map_tmul, exteriorPower.map_id,
    LinearMap.id_apply, Q.compactLeviDeterminantUntwist_inv_apply hC hB D hD i₀ h₀ Y ε,
    Q.compactOppositeNilradical_quotient_chain hC] using he

/-- The complementary cocycle attached to any prescribed absolute cycle
representative has this same averaged contraction; no summand is required
to be a cycle separately. -/
theorem compactLeviUntwistedDualityCyclesMap_projection
    (ξ : (K).cycles Q.degree) (z : Chains P.k Y.V Q.degree)
    (hξ : (K).iCycles Q.degree ξ =
      compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y Q.degree z)
    (v : Fin Q.degree → P.k) :
    letI := rationalChainComodule (cW) (cD) Q.degree
    ((L).iCycles Q.degree
      (Q.compactLeviUntwistedDualityCyclesMap hC hB D hD i₀ h₀ Y ε ξ)).val v =
      determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (CompactHecke.averageAtTrivial D hD i₀
          (quotientChainMap (H).toSubmodule Q.degree
            (exteriorChainMap LinearMap.id (linearMap (uY).inv) Q.degree z)))
        ((H).toSubmodule.mkQ ∘ v) := by
  letI := rationalChainComodule (cW) (cD) Q.degree
  have he := congrArg (fun f ↦ (f ξ).val v)
    (Q.compactLeviUntwistedDualityCyclesMap_i hC hB D hD i₀ h₀ Y ε)
  change ((L).iCycles Q.degree
      (Q.compactLeviUntwistedDualityCyclesMap hC hB D hD i₀ h₀ Y ε ξ)).val v =
    ((eY) ((aY).inv.f Q.degree ((K).iCycles Q.degree ξ))).val v at he
  rw [hξ] at he
  exact he.trans (Q.compactLeviUntwistedDualityTerm_projection hC hB D hD i₀ h₀ Y ε z v)

local notation "jC" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inl ℂ (C) (N))

private theorem contractionDegree_transport
    {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    {m j k : ℕ} (hm : m = j + k) (x : ⋀[ℂ]^j E)
    (ω : Module.Dual ℂ (⋀[ℂ]^m E)) (v : V) (a : Fin k → E) :
    determinantChainContraction m j k (x ⊗ₜ[ℂ] (ω ⊗ₜ[ℂ] v)) a =
      ω ((LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[ℂ]^n E) hm)).symm
        (wedgeProduct x (exteriorPower.ιMulti ℂ k a))) • v := by
  subst m
  exact determinantChainContraction_apply j k x ω v a

/-- Opposite-first contraction in the actual relative dimension uses the
same corrected determinant coordinate as the actual untwisted duality map. -/
theorem compactLeviOppositeContraction_relative_apply
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : ⋀[ℂ]^Q.degree (N)) (y : Fin Q.degree → N) (v : V) :
    determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
      (exteriorPower.map Q.degree (jN) x ⊗ₜ[ℂ]
        (((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1) ⊗ₜ[ℂ] v))
      ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y) =
      (conj (φ (exteriorPower.ιMulti ℂ Q.degree y)) * φ x) • v := by
  let a := exteriorPower.map Q.degree (jN) x
  have hy := (congrArg (exteriorPower.map Q.degree (jC))
    (conjugateExteriorEquiv_ιMulti Q.compactOppositeToPositiveConjugation Q.degree y)).trans
      (exteriorPower.map_apply_ιMulti (jC) (Q.compactOppositeToPositiveConjugation ∘ y))
  have he : (Q.compactLeviDeterminantDegreeEquiv hC).symm
      (wedgeProduct a (exteriorPower.ιMulti ℂ Q.degree
        ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y))) =
      Q.compactLeviOppositeTopExterior hC x (exteriorPower.ιMulti ℂ Q.degree y) :=
    congrArg (fun t : ⋀[ℂ]^Q.degree (W) ↦
      (Q.compactLeviDeterminantDegreeEquiv hC).symm (wedgeProduct a t)) hy.symm
  exact (contractionDegree_transport (Q.finrank_compactLeviQuotient_sum hC) a
    ((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1) v
      ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y)).trans
    (congrArg (fun z : ℂ ↦ z • v)
      ((congrArg ((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1) he).trans
        (Q.compactLeviOppositeDualDeterminant_pair hC hB φ x
          (exteriorPower.ιMulti ℂ Q.degree y))))

/-- With the original inducing form, this actual-dimension contraction is
the normalized coefficient pairing, including indefinite inducing forms. -/
theorem compactLeviOppositeContraction_relative_coefficient
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (hreal : P.AdjointDefinedOverReal) (Z : Representations.{u} Q.leviPair)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
    (x : ⋀[ℂ]^Q.degree (N)) (y : Fin Q.degree → N) (v w : Z.V) :
    determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
      (exteriorPower.map Q.degree (jN) x ⊗ₜ[ℂ]
        (((Q.compactLeviOppositeDualDeterminant hC hB φ).symm 1) ⊗ₜ[ℂ] b.toForm v w))
      ((jC) ∘ Q.compactOppositeToPositiveConjugation ∘ y) =
      Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ b
        (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) (x ⊗ₜ[ℂ] w) := by
  apply (Q.compactLeviOppositeContraction_relative_apply hC hB φ x y (b.toForm v w)).trans
  exact (lineTensorHermitianForm_tmul φ b.toForm
    (exteriorPower.ιMulti ℂ Q.degree y) x v w).symm

/-- Only the total finite representative is required to be a cycle.
The actual complementary cocycle is contraction of its averaged finite sum. -/
theorem compactLeviUntwistedDualityCyclesMap_nilradical_sum
    {α : Type*} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N)) (y : α → Y.V)
    (ξ : (K).cycles Q.degree)
    (hξ : (K).iCycles Q.degree ξ = ∑ a ∈ s,
      compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y Q.degree
        (exteriorPower.map Q.degree (J).incl.toLinearMap
          (exteriorPower.map Q.degree (N).incl.toLinearMap (w a)) ⊗ₜ[ℂ] y a))
    (v : Fin Q.degree → P.k) :
    letI := rationalChainComodule (cW) (cD) Q.degree
    ((L).iCycles Q.degree
      (Q.compactLeviUntwistedDualityCyclesMap hC hB D hD i₀ h₀ Y ε ξ)).val v =
      determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (CompactHecke.averageAtTrivial D hD i₀
          (∑ a ∈ s, exteriorPower.map Q.degree (jN) (w a) ⊗ₜ[ℂ] (ε.symm 1 ⊗ₜ[ℂ] y a)))
        ((H).toSubmodule.mkQ ∘ v) := by
  letI := rationalChainComodule (cW) (cD) Q.degree
  let z := ∑ a ∈ s, exteriorPower.map Q.degree (J).incl.toLinearMap
    (exteriorPower.map Q.degree (N).incl.toLinearMap (w a)) ⊗ₜ[ℂ] y a
  have hz : (K).iCycles Q.degree ξ =
      compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y Q.degree z := by
    simpa only [z, map_sum] using hξ
  have he := Q.compactLeviUntwistedDualityCyclesMap_projection hC hB D hD i₀ h₀ Y ε ξ z hz v
  simpa only [z, map_sum, exteriorChainMap, TensorProduct.map_tmul, exteriorPower.map_id,
    LinearMap.id_apply, Q.compactLeviDeterminantUntwist_inv_apply hC hB D hD i₀ h₀ Y ε,
    Q.compactOppositeNilradical_quotient_chain hC] using he

private theorem cyclesMap_finiteRepresentative {α : Type*}
    {K₁ K₂ : ChainComplex (ModuleCat.{u} ℂ) ℕ} (f : K₁ ⟶ K₂) (n : ℕ)
    (ξ : K₁.cycles n) (s : Finset α) (x : α → K₁.X n) (y : α → K₂.X n)
    (hξ : K₁.iCycles n ξ = ∑ i ∈ s, x i) (hf : ∀ i, f.f n (x i) = y i) :
    K₂.iCycles n (HomologicalComplex.cyclesMap f n ξ) = ∑ i ∈ s, y i := by
  have he := congrArg (fun g : K₁.cycles n ⟶ K₂.X n ↦ g ξ)
    (HomologicalComplex.cyclesMap_i f n)
  change K₂.iCycles n (HomologicalComplex.cyclesMap f n ξ) =
    f.f n (K₁.iCycles n ξ) at he
  rw [hξ, map_sum] at he
  exact he.trans (Finset.sum_congr rfl (fun i _ ↦ hf i))

/-- The value of the complementary cochain is the contraction of the
average of the given finite representative in the relative quotient. -/
abbrev IsFiniteCompactContraction {α : Type*} (s : Finset α)
    (w : α → ⋀[ℂ]^Q.degree (N)) (y : α → Y.V) (η : (K).cycles Q.degree)
    (v : Fin Q.degree → P.k) : Prop :=
    letI := rationalChainComodule (cW) (cD) Q.degree
    ((L).iCycles Q.degree (Q.compactLeviUntwistedDualityCyclesMap hC hB D hD i₀ h₀ Y ε
      η)).val v =
      determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
        (CompactHecke.averageAtTrivial D hD i₀
          (∑ a ∈ s, exteriorPower.map Q.degree (jN) (w a) ⊗ₜ[ℂ] (ε.symm 1 ⊗ₜ[ℂ] y a)))
        ((H).toSubmodule.mkQ ∘ v)

/-- The contraction formula for every cycle represented by a given
finite family of chains. The individual chains need not be cycles. -/
abbrev HasCompactContractionOnFamily
    {α : Type*} {C₁ : ChainComplex (ModuleCat.{u} ℂ) ℕ}
    (f : C₁ ⟶ (K)) (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N)) (y : α → Y.V)
    (x : α → C₁.X Q.degree) : Prop :=
    ∀ ξ : C₁.cycles Q.degree, (C₁.iCycles Q.degree ξ = ∑ a ∈ s, x a) →
    ∀ v : Fin Q.degree → P.k,
      Q.IsFiniteCompactContraction hC hB D hD i₀ h₀ Y ε s w y
        (HomologicalComplex.cyclesMap f Q.degree ξ) v

private theorem compactLeviUntwistedDualityCyclesMap_image
    {α : Type*} {C₁ : ChainComplex (ModuleCat.{u} ℂ) ℕ}
    (f : C₁ ⟶ (K)) (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N)) (y : α → Y.V)
    (x : α → C₁.X Q.degree)
    (hf : ∀ a, f.f Q.degree (x a) =
      compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y Q.degree
        (exteriorPower.map Q.degree (J).incl.toLinearMap
          (exteriorPower.map Q.degree (N).incl.toLinearMap (w a)) ⊗ₜ[ℂ] y a)) :
    Q.HasCompactContractionOnFamily hC hB D hD i₀ h₀ Y ε f s w y x := by
  intro ξ hξ v
  exact Q.compactLeviUntwistedDualityCyclesMap_nilradical_sum hC hB D hD i₀ h₀ Y ε s w y
    (HomologicalComplex.cyclesMap f Q.degree ξ)
    (cyclesMap_finiteRepresentative f Q.degree ξ s x _ hξ hf) v

/-- The contraction formula for a chain obtained by summing pure tensors. -/
abbrev HasCompactContractionOnTensors
    {α : Type*} {C₁ : ChainComplex (ModuleCat.{u} ℂ) ℕ} {E F : Type u}
    (f : C₁ ⟶ (K)) (y : E → F → Y.V) (x : ∀ n, (⋀[ℂ]^n (N)) → E → F → C₁.X n)
    (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N)) (z : α → E) (t : α → F) : Prop :=
  Q.HasCompactContractionOnFamily hC hB D hD i₀ h₀ Y ε f s w
    (fun i ↦ y (z i) (t i)) (fun i ↦ x Q.degree (w i) (z i) (t i))

/-- On generators the relative chain map is induced by the nilradical
inclusion and the prescribed pairing on its coefficients. -/
abbrev MapsCompactTensorGenerators
    {C₁ : ChainComplex (ModuleCat.{u} ℂ) ℕ} {E F : Type u}
    (f : C₁ ⟶ (K)) (y : E → F → Y.V) (x : ∀ n, (⋀[ℂ]^n (N)) → E → F → C₁.X n) : Prop :=
  ∀ n (w : ⋀[ℂ]^n (N)) (z : E) (t : F) (g' : C₁ ⟶ (K)) (a : C₁.X n) (b : Y.V),
    g' = f → a = x n w z t → b = y z t →
    g'.f n a = compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB Y n
      (exteriorPower.map n (J).incl.toLinearMap
        (exteriorPower.map n (N).incl.toLinearMap w) ⊗ₜ[ℂ] b)

/-- The formula on generators determines the contraction on every finite
representative whose sum is a cycle. -/
theorem compactContraction_of_tensors
    {α : Type*} {C₁ : ChainComplex (ModuleCat.{u} ℂ) ℕ} {E F : Type u}
    (f : C₁ ⟶ (K)) (y : E → F → Y.V) (x : ∀ n, (⋀[ℂ]^n (N)) → E → F → C₁.X n)
    (hf : Q.MapsCompactTensorGenerators hC hB Y f y x)
    (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N)) (z : α → E) (t : α → F) :
    Q.HasCompactContractionOnTensors hC hB D hD i₀ h₀ Y ε f y x s w z t :=
  Q.compactLeviUntwistedDualityCyclesMap_image hC hB D hD i₀ h₀ Y ε f s w
    (fun i ↦ y (z i) (t i)) (fun i ↦ x Q.degree (w i) (z i) (t i))
    (fun i ↦ hf Q.degree (w i) (z i) (t i) f (x Q.degree (w i) (z i) (t i))
      (y (z i) (t i)) rfl rfl rfl)

end ClassicalFPP.ProperThetaStableParabolic
