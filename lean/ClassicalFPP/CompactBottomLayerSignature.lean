import ClassicalFPP.CompactBottomLayerIsotypicRange
import ClassicalFPP.CompactBottomLayerQuotientInvariant
import ClassicalFPP.RationalMultiplicityTraceNondegenerate

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

/-- A scalar comparison of two sesquilinear forms pulled back to a tensor
product is determined by pairs of pure tensors. -/
private theorem compare_forms_on_tensor
    {M N V W : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : M ⊗[ℂ] N →ₗ[ℂ] V) (g : M ⊗[ℂ] N →ₗ[ℂ] W)
    (p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (q : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (c : ℂ)
    (hpure : ∀ (m n : M) (s t : N),
      p (f (m ⊗ₜ[ℂ] s)) (f (n ⊗ₜ[ℂ] t)) = c * q (g (m ⊗ₜ[ℂ] s)) (g (n ⊗ₜ[ℂ] t)))
    (x y : M ⊗[ℂ] N) : p (f x) (f y) = c * q (g x) (g y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | tmul m q =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
    | tmul n r => exact hpure m n q r
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]

/-- A tensor product pairing separates on the left if the form on the first
factor separates on the left and the second has a finite orthonormal basis. -/
theorem separatingLeft_of_tensor_pairing
    {M V W : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.IsSymm)
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (e : M ⊗[ℂ] V →ₗ[ℂ] W) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ m n v w, K (e (m ⊗ₜ[ℂ] v)) (e (n ⊗ₜ[ℂ] w)) = c * B m n * H v w) :
    ((K.comp e).compl₂ e).SeparatingLeft := by
  classical
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore H hH hp
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let b := stdOrthonormalBasis ℂ V
  have hb (i j) : H (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  intro x hx
  obtain ⟨m, hm⟩ := TensorProduct.eq_repr_basis_right b.toBasis x
  rw [m.sum_fintype _ (by intro i; simp only [TensorProduct.zero_tmul])] at hm
  have hz (j : Fin (Module.finrank ℂ V)) : m j = 0 := by
    apply hB
    intro n
    have h := hx (n ⊗ₜ[ℂ] b j)
    change K (e x) (e (n ⊗ₜ[ℂ] b j)) = 0 at h
    rw [← hm, map_sum, map_sum, LinearMap.sum_apply] at h
    simp only [OrthonormalBasis.coe_toBasis, he, hb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  simpa only [hz, TensorProduct.zero_tmul, Finset.sum_const_zero] using hm.symm

private theorem lineTensorForm_separatingLeft
    {L V : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V]
    (φ : L ≃ₗ[ℂ] ℂ) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.SeparatingLeft) :
    (lineTensorHermitianForm φ b).SeparatingLeft := by
  let e := lineTensorTrivialization (W := V) φ
  intro x hx
  have he : e x = 0 := by
    apply hb
    intro v
    have h : b (e x) (e (e.symm v)) = 0 := hx (e.symm v)
    rwa [e.apply_symm_apply] at h
  exact e.injective (he.trans e.map_zero.symm)

end ClassicalFPP

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local instance compactSignatureTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance compactSignatureQuotientAddGroup : AddCommGroup (QT) := Submodule.Quotient.addCommGroup _
local instance compactSignatureSourceAddGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local instance compactSignatureQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB
    (Q.compactOppositeTypeCoefficient hC hB T)
local instance compactSignatureSourceCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactOppositeDeterminantLeviCoaction hC hB Z
local instance compactSignatureMultiplicityAddGroup :
    AddCommGroup (TauCeti.Comodule.Hom ℂ B (QT) (U)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "M" => TauCeti.Comodule.Hom ℂ B (QT) (U)
local notation "ev" => evaluation (A := B) («U» := (QT)) (V := (U))

variable (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))
  (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
  (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)

local notation "s" => Q.compactBottomLayerQuotientSection hC hB T hreal bT hpos
local notation "coefficientForm" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ
local notation "compactForm" => Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z hreal HA
/-- The compact bottom-layer vector associated with a Levi multiplicity tensor
by the orthogonal section of the compact nilradical quotient. -/
def compactBottomLayerLeviTensorLift : M ⊗[ℂ] (QT) →ₗ[ℂ] ((BK).obj (UM)).V :=
  LinearMap.comp (Q.compactBottomLayerLeviTensorEvaluation D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T) (TensorProduct.map (LinearMap.id : M →ₗ[ℂ] M) (s))

local notation "lift" => Q.compactBottomLayerLeviTensorLift D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀ Z T hreal bT hpos

/-- Lifting the compact nilradical quotient by its Hermitian orthogonal section
compares the full coefficient and bottom-layer pairings. The ratio of the
dimensions is the ratio of their trace normalizations. -/
theorem compactBottomLayer_pairing_on_leviTensor
    (E : (BK) ≅ (RK))
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hT : T.IsIrreducible)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hpos)
    (x y : M ⊗[ℂ] (QT)) :
    (compactForm E) ((lift) x) ((lift) y) =
      ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
        (coefficientForm) ((ev) x) ((ev) y) := by
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT
    hreal bT hpos
  let : Nontrivial (QT) := hs.1
  let : Nontrivial T.V := hT.1
  have hdq : (Module.finrank ℂ (QT) : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) («M» := (QT))).ne'
  have hdt : (Module.finrank ℂ T.V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) («M» := T.V)).ne'
  have hpure (m n : M) (q r : QT) :
      (compactForm E) ((lift) (m ⊗ₜ[ℂ] q)) ((lift) (n ⊗ₜ[ℂ] r)) =
        ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
          (coefficientForm) ((ev) (m ⊗ₜ[ℂ] q)) ((ev) (n ⊗ₜ[ℂ] r)) := by
    simp only [compactBottomLayerLeviTensorLift, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    let a := Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m n
    have hc := Q.compactBottomLayerSignedDerivedForm_factorization D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hpos hpair m n ((s) q) ((s) r)
    have hq := Q.compactBottomLayerLeviIsotypic_pairing hC hB Z T hreal φ bZ hconn hT
      bT hpos m n q r
    have hnorm (a z d e : ℂ) (hd : d ≠ 0) (he : e ≠ 0) :
        (a / e) * z = (d / e) * ((a / d) * z) := by
      field_simp
    calc
      _ = (a / (Module.finrank ℂ T.V : ℂ)) * bT.toForm ((s) q) ((s) r) := hc
      _ = ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
          ((a / (Module.finrank ℂ (QT) : ℂ)) * bT.toForm ((s) q) ((s) r)) :=
        hnorm _ _ _ _ hdq hdt
      _ = _ := congrArg
        (fun z : ℂ ↦ ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) * z)
        hq.symm
  exact compare_forms_on_tensor (lift) (ev) (compactForm E) (coefficientForm)
    ((Module.finrank ℂ (QT) : ℂ) / (Module.finrank ℂ T.V : ℂ)) hpure x y


omit [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))] in
include S hS j₀ hj₀ in
set_option maxHeartbeats 500000 in
/-- For a nondegenerate inducing form, the multiplicity pairing on the
compact opposite-nilradical quotient is nondegenerate. -/
theorem compactBottomLayerLeviMultiplicityForm_nondegenerate_of_nondegenerate
    (hconn : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
    (hT : T.IsIrreducible) (hZ : bZ.toForm.Nondegenerate) :
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos).Nondegenerate := by
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hC hB T hconn hT
    hreal bT hpos
  have hz : (coefficientForm).SeparatingLeft := by
    unfold compactBottomLayerCoefficientSourceForm
    exact lineTensorForm_separatingLeft φ bZ.toForm hZ.1
  let A := Q.compactBottomLayerLeviMultiplicityAdjointHom hC hB Z T hreal φ bZ bT hpos
  exact RationalComodule.multiplicityTrace_nondegenerate hB
    (CompactHecke.localUnit S hS (Singleton.singleton j₀))
    (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
    (CompactHecke.integralAtTrivial_one S hS j₀ hj₀) hs
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos) (coefficientForm) hz
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos)
    (Q.compactBottomLayerLeviMultiplicityForm_symm hC hB Z T hreal φ bZ bT hpos)
    A
    (Q.compactBottomLayerLeviMultiplicityAdjointHom_evaluation hC hB Z T hreal φ bZ bT hpos)
    (fun m n ↦ Q.compactBottomLayerLeviMultiplicityForm_eq_trace
      hC hB Z T hreal φ bZ bT hpos m n (A m).toLinearMap
      (Q.compactBottomLayerLeviMultiplicityAdjointHom_evaluation hC hB Z T hreal φ bZ bT hpos m))

end ClassicalFPP.ProperThetaStableParabolic
