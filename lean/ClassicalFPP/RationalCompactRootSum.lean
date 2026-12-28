import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.CompactExteriorHighestFrame
import ClassicalFPP.CompactHighestVectorType
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.ReductiveHighestWeightOrbit
import ClassicalFPP.DominantCharacter
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.PairTrivialCoefficients

/-! Rational realization of the sum of the positive compact roots. -/

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "N" => positiveRootSubalgebra D.h D.positiveElement
local notation "R" => fun α : D.h.root ↦ (rootSpace D.h (α.1 : D.h → ℂ)).toSubmodule

open scoped Classical in
/-- The sum of the compact roots positive on the specified Cartan element. -/
def compactPositiveRootSum (D : CompactWeightData P) : Module.Dual ℂ D.h :=
  ∑ α ∈ Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re),
    α.1.toLinear

open scoped Classical in
private theorem compactPositive_eq_biSup_roots :
    (N).toSubmodule = ⨆ α ∈ (Finset.univ.filter
      (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re)), (R α) := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup₂_le fun a ha ↦ ?_
    by_cases hbot : rootSpace D.h (a : D.h → ℂ) = ⊥
    · rw [hbot, LieSubmodule.bot_toSubmodule]
      exact bot_le
    have han : a ≠ 0 := fun he ↦ by
      simp only [he, LinearMap.zero_apply, Complex.zero_re, lt_irrefl] at ha
    let β : LieModule.Weight ℂ D.h P.k := ⟨a, hbot⟩
    have hβ : β.IsNonZero := by
      intro he
      apply han
      exact LinearMap.ext (congrFun he)
    let α : D.h.root := ⟨β, by simpa [LieSubalgebra.root] using hβ⟩
    exact le_iSup_of_le α (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) le_rfl)
  · refine iSup₂_le fun α ha ↦ ?_
    exact le_iSup_of_le α.1.toLinear (le_iSup_of_le (Finset.mem_filter.mp ha).2 le_rfl)

private def positiveCartanAction (t : D.h) : Module.End ℂ N :=
  (LieAlgebra.ad ℂ P.k (t : P.k)).restrict (fun _ hx ↦
    (show LieSubmodule ℂ D.h P.k from
      ⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a D.positiveElement).re),
        rootSpace D.h (a : D.h → ℂ)).lie_mem (x := t) hx)

set_option maxHeartbeats 850000 in
include C in
private theorem positiveCartanAction_trace (t : D.h) :
    LinearMap.trace ℂ N (positiveCartanAction t) = compactPositiveRootSum D t := by
  classical
  let S := Finset.univ.filter fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re
  let F := LieAlgebra.ad ℂ P.k (t : P.k)
  have hF (α : D.h.root) : Set.MapsTo F (R α) (R α) := fun _ hx ↦
    (rootSpace D.h (α.1 : D.h → ℂ)).lie_mem hx
  have hind : iSupIndep (fun α : S ↦ (R α.val)) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ D.h P.k)).comp
      (Subtype.val_injective.comp Subtype.val_injective)
  have htrace (α : D.h.root) :
      LinearMap.trace ℂ (R α) (F.restrict (hF α)) = α.1 t := by
    have he : F.restrict (hF α) = α.1 t • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ⁅(t : P.k), (x : P.k)⁆ = α.1 t • (x : P.k)
      exact C.compactRootSpace_lie_eq_smul α.1.toLinear x.property t
    rw [he, map_smul, LinearMap.trace_id, finrank_compactRootSpace α, Nat.cast_one, smul_eq_mul, mul_one]
  have hN : Set.MapsTo F (N).toSubmodule (N).toSubmodule :=
    fun _ hx ↦ (show LieSubmodule ℂ D.h P.k from
      ⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a D.positiveElement).re),
        rootSpace D.h (a : D.h → ℂ)).lie_mem (x := t) hx
  change LinearMap.trace ℂ (N).toSubmodule (F.restrict hN) = _
  rw [LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup («N» := fun α ↦ R α) S hind hF
      (N).toSubmodule compactPositive_eq_biSup_roots hN, compactPositiveRootSum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ htrace α

include C in
private theorem positiveAdjoint_trace_zero (y : N) :
    LinearMap.trace ℂ N (LieAlgebra.ad ℂ N y) = 0 := by
  classical
  let T := positiveCartanAction D.positiveElement
  let L := (LinearMap.trace ℂ N).comp (LieAlgebra.ad ℂ N).toLinearMap
  have h (a : Module.Dual ℂ D.h) (ha : 0 < (a D.positiveElement).re)
      (x : N) (hx : (x : P.k) ∈ rootSpace D.h (a : D.h → ℂ)) : L x = 0 := by
    have he : T x = a D.positiveElement • x := by
      apply Subtype.ext
      exact C.compactRootSpace_lie_eq_smul a hx D.positiveElement
    have hLie : ⁅T, LieAlgebra.ad ℂ N x⁆ = LieAlgebra.ad ℂ N (T x) := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change ⁅(D.positiveElement : P.k), ⁅(x : P.k), (z : P.k)⁆⁆ -
        ⁅(x : P.k), ⁅(D.positiveElement : P.k), (z : P.k)⁆⁆ =
        ⁅⁅(D.positiveElement : P.k), (x : P.k)⁆, (z : P.k)⁆
      exact (lie_lie _ _ _).symm
    have ht := LinearMap.trace_lie T (LieAlgebra.ad ℂ N x)
    rw [hLie, he, map_smul, map_smul, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (fun hzero ↦ by
      rw [hzero, Complex.zero_re] at ha
      exact (lt_irrefl _ ha))
  let S := (LinearMap.ker L).map (N).incl.toLinearMap
  have hs : (N).toSubmodule ≤ S := by
    change (⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a D.positiveElement).re),
      rootSpace D.h (a : D.h → ℂ)).toSubmodule ≤ S
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    let z : N := ⟨x, LieSubmodule.mem_iSup_of_mem a (LieSubmodule.mem_iSup_of_mem ha hx)⟩
    exact ⟨z, LinearMap.mem_ker.mpr (h a ha z hx), rfl⟩
  obtain ⟨z, hz, he⟩ := hs y.property
  exact LinearMap.mem_ker.mp ((Subtype.ext he : z = y) ▸ hz)

include C in
/-- The top exterior power of the positive compact root subalgebra
produces the sum of the positive roots as a highest weight of a genuine
rational compact type. -/
theorem exists_compactType_compactPositiveRootSum :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (compactPositiveRootSum D) := by
  let hA := C.ambientPoints
  let K := P.compactLiePair hA
  have hder (Y : AlgebraicGroupLieAlgebra ℂ A) (x : P.k) :
      letI := K.adjoint
      TauCeti.Comodule.coactComponent (tangentFunctional A Y) x = ⁅K.inclusion Y, x⁆ := by
    letI := K.adjoint
    letI := P.pairCoordinates.adjoint
    let j : TauCeti.Comodule.Hom ℂ A P.k (ℂ ⊗[ℝ] g₀) :=
      ⟨P.k.incl.toLinearMap, P.compactLiePair_adjoint hA⟩
    apply Subtype.ext
    exact (differential_natural Y j x).symm.trans
      ((P.adjoint_differential Y (j x)).trans
        (congrArg (fun z ↦ ⁅z, j x⁆) (DFunLike.congr_fun (P.compactLiePair_inclusion hA) Y).symm))
  let V := Representations.adjointModule K (P.compactLiePair_preservesBracket hA) hder
  let S : Submodule ℂ V.V := (N).toSubmodule
  letI : FiniteDimensional ℂ V.V :=
    show FiniteDimensional ℂ P.k from
      Module.Finite.of_injective P.k.incl.toLinearMap Subtype.val_injective
  letI : FiniteDimensional ℂ S :=
    Module.Finite.of_injective S.subtype Subtype.val_injective
  let W := V.exteriorPowerModule hA (Module.finrank ℂ N)
  obtain ⟨v, hv, hcart, hpos⟩ := Representations.exists_highestFrame_exteriorPower
    hA V D.h N (compactPositiveRootSum D) S positiveCartanAction
    (fun y ↦ LieAlgebra.ad ℂ N y) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (positiveCartanAction_trace C) (positiveAdjoint_trace_zero C)
  letI : Module.Finite ℂ W.V := inferInstanceAs (Module.Finite ℂ (⋀[ℂ]^(Module.finrank ℂ N) P.k))
  exact P.exists_compactType_of_finite_rational_highestVector hA D W _ v hv hcart hpos

private theorem exists_compactType_of_add_highestWeight
    (δ₁ δ₂ : CompactType A₀) (μ₁ μ₂ : C.Weight)
    (h₁ : D.IsHighestWeight δ₁ μ₁) (h₂ : D.IsHighestWeight δ₂ μ₂) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (μ₁ + μ₂) := by
  let hA := C.ambientPoints
  let V := P.compactTypePairLift hA δ₁
  let W := P.compactTypePairLift hA δ₂
  let T := Representations.tensorProduct V W hA
  letI : Module.Finite ℂ V.V := Module.Finite.of_injective
    (ULift.moduleEquiv : V.V ≃ₗ[ℂ] (Fin δ₁.dim → ℂ)).toLinearMap ULift.down_injective
  letI : Module.Finite ℂ W.V := Module.Finite.of_injective
    (ULift.moduleEquiv : W.V ≃ₗ[ℂ] (Fin δ₂.dim → ℂ)).toLinearMap ULift.down_injective
  letI : Module.Finite ℂ T.V := inferInstanceAs (Module.Finite ℂ (V.V ⊗[ℂ] W.V))
  obtain ⟨v, hv, hvH, hvN⟩ := P.compactTypePairLift_highest hA D δ₁ μ₁ h₁
  obtain ⟨w, hw, hwH, hwN⟩ := P.compactTypePairLift_highest hA D δ₂ μ₂ h₂
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  have hnonzero : (v ⊗ₜ[ℂ] w : T.V) ≠ 0 := by
    intro he
    exact hv (by simpa only [LinearMap.tensorComponent_tmul, hφ, one_smul, map_zero]
      using congrArg (LinearMap.tensorComponent φ) he)
  apply P.exists_compactType_of_finite_rational_highestVector hA D T (μ₁ + μ₂)
    (v ⊗ₜ[ℂ] w) hnonzero
  · intro H
    rw [Representations.tensorProduct_action_tmul, hvH H, hwH H,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, LinearMap.add_apply] <;> rfl
  · intro X
    rw [Representations.tensorProduct_action_tmul, hvN X, hwN X,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add] <;> rfl

include C in
/-- Every nonnegative integral multiple of the sum of the positive
compact roots is the highest weight of a rational compact type. -/
theorem exists_compactType_nsmul_compactPositiveRootSum (m : ℕ) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (m • compactPositiveRootSum D) := by
  obtain ⟨δ, hδ⟩ := C.exists_compactType_compactPositiveRootSum
  induction m with
  | zero =>
      let K := P.compactLiePair C.ambientPoints
      let V := Representations.trivialCoefficients K (ModuleCat.of ℂ (ULift.{u} ℂ))
      letI : Module.Finite ℂ V.V := Module.Finite.of_injective
        (ULift.moduleEquiv : V.V ≃ₗ[ℂ] ℂ).toLinearMap ULift.down_injective
      exact P.exists_compactType_of_finite_rational_highestVector C.ambientPoints D V
        (0 • compactPositiveRootSum D) (1 : ULift.{u} ℂ)
        (show (1 : ULift.{u} ℂ) ≠ 0 from one_ne_zero)
        (by
          intro H
          rw [zero_smul]
          change (0 : ULift.{u} ℂ) = (0 : ℂ) • (1 : ULift.{u} ℂ)
          rw [zero_smul])
        (by intro X; rfl)
  | succ m ih =>
      obtain ⟨δ', hδ'⟩ := ih
      rw [succ_nsmul]
      exact C.exists_compactType_of_add_highestWeight δ' δ _ _ hδ' hδ

local instance : HasCentralRadical ℂ P.k := P.compact_hasCentralRadical
local notation "J" => derivedSeries ℂ P.k 1
local notation "b" => D.h.comap (J).incl
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
local instance : IsKilling ℂ J := isKilling_derivedSeries

omit [P.pairCoordinates.Presentation]

private theorem compactPositiveRootSum_on_derivedCartan
    (H t : b) (e : D.h.root ≃ (b).root)
    (he : ∀ (α : D.h.root) (t : b), (e α).1 t = α.1 ⟨t.1.1, t.2⟩)
    (hH : ∀ α : D.h.root, (e α).1 H = α.1 D.positiveElement) :
    compactPositiveRootSum D ⟨t.1.1, t.2⟩ =
      ∑ α ∈ Finset.univ.filter (fun α : (b).root ↦ 0 < (α.1 H).re), α.1 t := by
  classical
  simp only [compactPositiveRootSum, LinearMap.sum_apply, Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro α
  simp only [hH, he]
  by_cases hp : 0 < (α.1 D.positiveElement).re
  · simp only [if_pos hp, LieModule.Weight.toLinear_apply]
  · simp only [if_neg hp, LinearMap.zero_apply]

set_option maxHeartbeats 850000 in
/-- Restriction of the compact root sum to the derived Cartan is twice
the half-sum for the corresponding chamber of the derived algebra. -/
theorem compactPositiveRootSum_restrict_derivedCartan
    (H : b) (hreg : ∀ α : (b).root, (α.1 H).re ≠ 0)
    (e : D.h.root ≃ (b).root)
    (he : ∀ (α : D.h.root) (t : b), (e α).1 t = α.1 ⟨t.1.1, t.2⟩)
    (hH : ∀ α : D.h.root, (e α).1 H = α.1 D.positiveElement) :
    let T : PositiveCartan J := ⟨b, H, hreg⟩
    (compactPositiveRootSum D).comp (PositiveCartan.derivedCartanIncl D.h) =
      (2 : ℂ) • T.rho := by
  classical
  intro T
  apply LinearMap.ext
  intro t
  change compactPositiveRootSum D ⟨t.1.1, t.2⟩ = ((2 : ℂ) • T.rho) t
  refine (compactPositiveRootSum_on_derivedCartan H t e he hH).trans ?_
  change (∑ α ∈ Finset.univ.filter (fun α : (b).root ↦ 0 < (α.1 H).re), α.1 t) =
    ((2 : ℂ) • ((1 / 2 : ℂ) •
      ∑ α ∈ Finset.univ.filter (fun α : (b).root ↦ 0 < (α.1 H).re),
        (IsKilling.rootSystem b).root α)) t
  simp only [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
    LinearMap.sum_apply, IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply]

set_option maxHeartbeats 850000 in
/-- The rational compact root-sum weight has value two on each positive
simple coroot of the derived compact Lie algebra. The positive system
is the restriction of the prescribed ambient compact positive system. -/
theorem compactPositiveRootSum_derived_simpleCoroot
    (H : b) (e : D.h.root ≃ (b).root)
    (he : ∀ (α : D.h.root) (t : b), (e α).1 t = α.1 ⟨t.1.1, t.2⟩)
    (hH : ∀ α : D.h.root, (e α).1 H = α.1 D.positiveElement)
    (base : (IsKilling.rootSystem b).Base)
    (hbase : ∀ α : (b).root, base.IsPos α ↔ 0 < (α.1 H).re)
    (i : base.support) :
    compactPositiveRootSum D
      ⟨(IsKilling.coroot i.val.val).1.1, (IsKilling.coroot i.val.val).2⟩ = 2 := by
  classical
  let t : b := IsKilling.coroot i.val.val
  let P₀ := IsKilling.rootSystem b
  have hsum : compactPositiveRootSum D ⟨t.1.1, t.2⟩ =
      ∑ α ∈ Finset.univ.filter base.IsPos, (P₀.root α) t := by
    have hfilter : Finset.univ.filter (fun α : (b).root ↦ 0 < (α.1 H).re) =
        Finset.univ.filter base.IsPos :=
      Finset.filter_congr (fun α _ ↦ (hbase α).symm)
    simpa only [hfilter, P₀, IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply]
      using compactPositiveRootSum_on_derivedCartan H t e he hH
  have htwo := simple_coroot_complex_halfSum P₀ base i.val i.property
  change ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter base.IsPos, P₀.root α) t = 1 at htwo
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at htwo
  change compactPositiveRootSum D ⟨t.1.1, t.2⟩ = 2
  rw [hsum]
  let S := ∑ α ∈ Finset.univ.filter base.IsPos, (P₀.root α) t
  have hhalf : (1 / 2 : ℂ) * S = 1 := htwo
  calc
    S = 2 * ((1 / 2 : ℂ) * S) := by ring
    _ = 2 := by rw [hhalf, mul_one]

end ClassicalFPP.BottomLayerCartan
