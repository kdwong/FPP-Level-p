import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleHomSpace
import ClassicalFPP.SectionFourProposition45
import ClassicalFPP.SectionFourZeroSignIsotypic
import ClassicalFPP.SectionFourZeroSignActionTensor

/-! Detection in the normalized principal series without discrete planes. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

open Module Representation WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 250000
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n k b : ℕ}
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "W" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalNativeSymplecticMatrixCoordinates (n + 1)
local notation "N" => originalZeroFinePrincipalData (n + 1)
local notation "ev₀" => zeroPrincipalEvaluation (r := n + 1) (T := zeroSignCartanPair (n + 1)) (N)
local notation "act₀" => zeroPrincipalCompactCoaction (r := n + 1) (T := zeroSignCartanPair (n + 1)) (N)
local notation "V₀" => Fin (n + 1) → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "B₀" => Pi.basisFun ℂ (Fin (n + 1))
local notation "M₀" => symmetricMatrices (Fin (n + 1))

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((B₀).exteriorPower i)

private def HasComoduleLinearMap {B U V : Type*} [CommRing B] [Bialgebra ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (cU : TauCeti.Comodule ℂ B U) (cV : TauCeti.Comodule ℂ B V) (f : U →ₗ[ℂ] V) : Prop :=
  letI := cU
  letI := cV
  ∃ F : TauCeti.Comodule.Hom ℂ B U V, F.toLinearMap = f

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

private def nonzero_difference_on_isotypic {G U V : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ G U) (ρ : Representation ℂ G V)
    (D₁ D₀ : Module.Dual ℂ V) : Prop :=
  ∃ x : isotypic τ ρ, (D₁ - D₀) x.val ≠ 0

private abbrev ZeroSignFamily (δ : CompactType A₀) (S : Set.powersetCard (Fin (n + 1)) k) :=
  ∀ η : Module.Dual ℂ V₀, homSpace δ.action (act₀ (centralSubsetSignModule S.val) η)

private def zeroSignFamilyDetects (δ τ : CompactType A₀)
    (S : Set.powersetCard (Fin (n + 1)) k) (J : Finset (Fin (n + 1)))
    (d : RationalRepresentation A₀ M₀) (f : ZeroSignFamily δ S) : Prop :=
  ∀ (ν : Module.Dual ℂ V₀) (v : ℂ), v ≠ 0 →
    let ν' := ν + v • zeroMovingLineDirection J
    let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
    let D := fun η ↦ zeroSignEvaluatedLowerAction (n := n + 1) (k := k)
      (U := Fin δ.dim → ℂ) δ.action S η (f η)
    nonzero_difference_on_isotypic (G := K₀) (U := Fin τ.dim → ℂ)
       (V := M₀ ⊗[ℂ] (Fin δ.dim → ℂ))
       (pointRepresentation (B := A) τ.action) ρ (D ν') (D ν)

private theorem compact_detection
    (δ τ : CompactType A₀) (hkb : n + 1 = k + b)
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (signDetectingWeight 0 k b i : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) (J : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ J) (hiS : i ∈ S.val)
    (hk : 0 < k) (d : RationalRepresentation A₀ M₀)
    (hd : ∀ (a : K₀) B, atPoint a.ofConv d B = dualSymmetricCongruence ((C).points a) B)
    (I : letI := δ.action; letI := centralNativeCompactExterior (n + 1) k;
        TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) (E[k]))
    (hI : Function.Bijective I) :
    let φ := TensorProduct.dualDistrib ℂ M₀ E[k]
      (symmetricTraceDualEquiv (signMovingDiagonal id J) ⊗ₜ[ℂ] ((B₀).exteriorPower k).coord S)
    ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action)
      ((pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)),
        φ (TensorProduct.map LinearMap.id
          (letI := δ.action; letI := centralNativeCompactExterior (n + 1) k; I.toLinearMap) x.val) ≠ 0 := by
  intro ψ
  let _ := δ.action
  let _ := τ.action
  let _ := centralNativeCompactExterior (n + 1) k
  let _ := centralNativeExteriorTensorDetInverse (n + 1) (0 + k - 1 + b) (0 + k - 1)
  have hτn : n + 1 = 2 * 0 + k + b := by simpa only [Nat.mul_zero, Nat.zero_add] using hkb
  obtain ⟨F, _, u, _, hu⟩ := signDetectingType_complementaryColumns τ hτ hk hτn
  have hd1 : n + 1 = (0 + k - 1 + b) + 1 := by omega
  have hd2 : n + 1 = (0 + k - 1) + (1 + b) := by omega
  have hm : Module.finrank ℂ V₀ = b + k := by simp; omega
  let T : Set.powersetCard (Fin (n + 1)) b := ⟨S.valᶜ, by
    change S.valᶜ.card = b
    rw [Finset.card_compl, Fintype.card_fin, S.prop]
    omega⟩
  let U : Set.powersetCard (Fin (n + 1)) (b + k) := ⟨Finset.univ, by
    change (Finset.univ : Finset (Fin (n + 1))).card = b + k
    rw [Finset.card_univ, Fintype.card_fin]
    omega⟩
  let ω := ((B₀).exteriorPower (b + k)).coord U
  have hω : ω ≠ 0 := by
    intro h
    simpa [ω] using LinearMap.congr_fun h ((B₀).exteriorPower (b + k) U)
  let ρd := pointRepresentation (B := A) d
  let ρδ := pointRepresentation (B := A) δ.action
  let ρE := pointRepresentation (B := A) (centralNativeCompactExterior (n + 1) k)
  let ρτ := pointRepresentation (B := A) τ.action
  let φ := TensorProduct.dualDistrib ℂ M₀ E[k]
    (symmetricTraceDualEquiv (signMovingDiagonal id J) ⊗ₜ[ℂ] ((B₀).exteriorPower k).coord S)
  have hφ : ∃ x : isotypic (K := K₀) ρτ (ρd.tprod ρE), φ x.val ≠ 0 :=
    @zeroSignExterior_movingFunctional_detected (n + 1) b k (Fin τ.dim → ℂ)
      inferInstance inferInstance (0 + k - 1 + b) (0 + k - 1) τ.action d hd hd1 hd2 hm
      F.toLinearMap F.map_coact ⟨u, hu⟩ ω hω S T rfl J i hi hiS
  let I₁ : ρδ.IntertwiningMap ρE :=
    I.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (fun p u ↦ (atPoint_natural p.ofConv I.toLinearMap I.map_coact u).symm)
  let I₂ := I₁.lTensor ρd
  have hI₂ : Function.Bijective I₂ :=
    ((LinearEquiv.ofBijective I.toLinearMap hI).lTensor M₀).bijective
  let L := I₂.ofBijective hI₂
  have hx : ∃ x : isotypic (K := K₀) ρτ (ρd.tprod ρδ), φ (L x.val) ≠ 0 :=
    @exists_isotypic_evaluation_ne_zero_of_equiv
      K₀ (Fin τ.dim → ℂ) (M₀ ⊗[ℂ] (Fin δ.dim → ℂ)) (M₀ ⊗[ℂ] E[k])
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      ρτ (ρd.tprod ρδ) (ρd.tprod ρE) L φ hφ
  exact hx

/-- For the original minimal principal series, a moving sign line makes
the difference of the evaluated actions nonzero on the full detecting
isotypic space of the lower noncompact tensor with the lowest type. -/
theorem zeroSignPrincipal_matched_evaluated_action_detects
    (δ τ : CompactType A₀) (hkb : n + 1 = k + b)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (signDetectingWeight 0 k b i : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) (J : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ J) (hiS : i ∈ S.val) :
    let Z : Representations.{0} (zeroSignCartanPair (n + 1)) := centralSubsetSignModule S.val
    let _ := δ.action
    ∃ d : RationalRepresentation A₀ M₀,
      (letI := (P).adjoint
       HasComoduleLinearMap (B := A) (U := M₀) (V := (W).noncompact)
         d (W).noncompact.instComodule (symplecticNativeLower (C) (W))) ∧
      ∃ f : ZeroSignFamily δ S,
        (∀ ν, f ν ≠ 0) ∧
          (∀ ν ν' (u : Fin δ.dim → ℂ),
            ev₀ Z ν ((let _ := act₀ Z ν; (f ν).toLinearMap) u) =
            ev₀ Z ν' ((let _ := act₀ Z ν'; (f ν').toLinearMap) u)) ∧
          zeroSignFamilyDetects δ τ S J d f := by
  intro Z instδ
  have hk : 0 < k := by
    have hs := Finset.card_pos.mpr ⟨i, hiS⟩
    rwa [S.prop] at hs
  have hkn : k ≤ n + 1 := by omega
  let _ := (P).adjoint
  let _ := τ.action
  let _ := centralNativeCompactExterior (n + 1) k
  let _ := centralNativeExteriorTensorDetInverse (n + 1) (0 + k - 1 + b) (0 + k - 1)
  refine (exists_symplecticNativeLowerCoaction (C) (W)
    (compactCoordinateAlgebraicPointsSeparate (n + 1))).elim fun d hd' ↦ ?_
  have hdF := hd'.1
  have hd := hd'.2
  refine (zeroExterior_exists_principal_evaluation_coordinate hkn δ hδ S).elim fun I hI' ↦ ?_
  have hI := hI'.1
  refine (Classical.axiomOfChoice hI'.2).elim fun f hf ↦ ?_
  have he := fun ν ↦ (hf ν).2
  refine (compact_detection δ τ hkb hτ S J i hi hiS hk d hd I hI).elim fun x hx ↦ ?_
  have hdetect : zeroSignFamilyDetects δ τ S J d f := by
    intro ν v hv ν' ρ D
    refine ⟨x, ?_⟩
    have hh := zeroSignEvaluatedLowerAction_sub (n := n + 1) (k := k) (U := Fin δ.dim → ℂ)
      δ.action S J ν v f I.toLinearMap he
    exact (LinearMap.congr_fun hh x.val).trans_ne
      (mul_ne_zero (mul_ne_zero hv (neg_ne_zero.mpr Complex.I_ne_zero)) hx)
  exact ⟨d, hdF, f, fun ν ↦ (hf ν).1, fun ν ν' u ↦ (he ν u).trans (he ν' u).symm, hdetect⟩

private theorem forget_evaluation_condition {D F : Type*}
    {p : D → Prop} {q r : F → Prop} {s : D → F → Prop}
    (h : ∃ d, p d ∧ ∃ f, q f ∧ r f ∧ s d f) :
    ∃ d, p d ∧ ∃ f, q f ∧ s d f := by
  obtain ⟨d,hd,f,hf,_,hs⟩ := h
  exact ⟨d,hd,f,hf,hs⟩

/-- The evaluated detecting action on the original minimal principal
series, with the inducing evaluations suppressed from the conclusion. -/
theorem zeroSignPrincipal_evaluated_action_detects
    (δ τ : CompactType A₀) (hkb : n + 1 = k + b)
    (hδ : (W).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (hτ : (W).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (signDetectingWeight 0 k b i : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) (J : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : i ∈ J) (hiS : i ∈ S.val) :
    let Z : Representations.{0} (zeroSignCartanPair (n + 1)) := centralSubsetSignModule S.val
    let _ := δ.action
    ∃ d : RationalRepresentation A₀ M₀,
      (letI := (P).adjoint
       HasComoduleLinearMap (B := A) (U := M₀) (V := (W).noncompact)
         d (W).noncompact.instComodule (symplecticNativeLower (C) (W))) ∧
      ∃ f : ZeroSignFamily δ S,
        (∀ ν, f ν ≠ 0) ∧
          zeroSignFamilyDetects δ τ S J d f := by
  intro Z instδ
  have h := zeroSignPrincipal_matched_evaluated_action_detects
    (n := n) (k := k) (b := b) δ τ hkb hδ hτ S J i hi hiS
  exact forget_evaluation_condition (D := RationalRepresentation A₀ M₀) h

end ClassicalFPP.SectionFour
