import ClassicalFPP.AbsoluteEnvelopingHomology
import ClassicalFPP.RelativePBWLeft
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open CategoryTheory LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] (N : LieSubalgebra ℂ g)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ N.incl

private abbrev radicalBracket : N →ₗ[ℂ] N →ₗ[ℂ] N := (LieAlgebra.ad ℂ N).toLinearMap
local notation "b" => radicalBracket N

/-- The action of the subalgebra on the ambient enveloping algebra by
negative right multiplication. -/
abbrev subalgebraEnvelopingChainAction : N →ₗ[ℂ] Module.End ℂ (U g) :=
  envelopingChainAction.comp N.incl.toLinearMap

local notation "ρ" => subalgebraEnvelopingChainAction N

/-- The ordinary exterior chains of a subalgebra with ambient enveloping
coefficients. The ambient enveloping algebra acts on the left factor. -/
abbrev inducedEnvelopingChains (n : ℕ) := U g ⊗[ℂ] (⋀[ℂ]^n N)

local notation "K" => inducedEnvelopingChains N

/-- Interchanging the factors identifies the exterior chains with the
ordinary Chevalley–Eilenberg chains. -/
def inducedEnvelopingChainsSwap (n : ℕ) : K n ≃ₗ[ℂ] Chains N (U g) n :=
  TensorProduct.comm ℂ _ _

local notation "swap" => inducedEnvelopingChainsSwap N

local instance swappedInducedChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains N (U g) n) :=
  TensorProduct.addCommGroup

private theorem swap_smul (j : ℕ) (a : U g) (w : K j) :
    swap j (a • w) =
      exteriorChainMap (LinearMap.id : N →ₗ[ℂ] N) (LinearMap.mulLeft ℂ a) j (swap j w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, map_add]
  | tmul v x =>
    change x ⊗ₜ[ℂ] (a * v) =
      TensorProduct.map (exteriorPower.map j (LinearMap.id : N →ₗ[ℂ] N))
        (LinearMap.mulLeft ℂ a) (x ⊗ₜ[ℂ] v)
    rw [TensorProduct.map_tmul, exteriorPower.map_id, LinearMap.id_apply, LinearMap.mulLeft_apply]

/-- The Chevalley–Eilenberg boundary, linear over the ambient enveloping
algebra acting by left multiplication. -/
def inducedEnvelopingBoundary (n : ℕ) : K (n + 1) →ₗ[U g] K n :=
  { toAddHom := (((swap n).symm.toLinearMap.comp (boundary ρ b n)).comp
      (swap (n + 1)).toLinearMap).toAddMonoidHom
    map_smul' := fun a w ↦ by
      apply (swap n).injective
      change swap n ((swap n).symm (boundary ρ b n (swap (n + 1) (a • w)))) =
        swap n (a • (swap n).symm (boundary ρ b n (swap (n + 1) w)))
      rw [LinearEquiv.apply_symm_apply, swap_smul, swap_smul, LinearEquiv.apply_symm_apply]
      have h := exteriorChainMap_boundary ρ b ρ b (LinearMap.id : N →ₗ[ℂ] N)
        (LinearMap.mulLeft ℂ a) (fun _ _ ↦ rfl)
        (fun x v ↦ leftMultiplication_intertwines_envelopingChainAction a (x : g) v)
        (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) n
      exact (LinearMap.congr_fun h (swap (n + 1) w)).symm }

local notation "d" => inducedEnvelopingBoundary N

@[simp]
theorem inducedEnvelopingChainsSwap_boundary (n : ℕ) (w : K (n + 1)) :
    swap n (d n w) = boundary ρ b n (swap (n + 1) w) :=
  (swap n).apply_symm_apply _

/-- Two successive induced exterior boundaries compose to zero. -/
theorem inducedEnvelopingBoundary_sq (n : ℕ) : (d n).comp (d (n + 1)) = 0 := by
  apply LinearMap.ext
  intro w
  apply (swap n).injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    inducedEnvelopingChainsSwap_boundary]
  have h := boundary_square_zero ρ b (n := n) (fun x y ↦ (lie_skew y x).symm)
    (fun x y v ↦ by
      change envelopingChainAction (x : g) (envelopingChainAction (y : g) v) =
        envelopingChainAction ⁅(x : g), (y : g)⁆ v +
          envelopingChainAction (y : g) (envelopingChainAction (x : g) v)
      exact envelopingChainAction_compatible (x : g) (y : g) v)
    (fun x y z ↦ leibniz_lie x y z)
  exact LinearMap.congr_fun h _

set_option maxHeartbeats 1400000 in
/-- The induced exterior complex is exact in every positive degree.
The restriction of the ambient enveloping algebra is free by the
Poincaré–Birkhoff–Witt theorem. -/
theorem inducedEnvelopingBoundary_exact [FiniteDimensional ℂ g] (n : ℕ) :
    Function.Exact (d (n + 1)) (d n) := by
  let _ : Module (U N) (U g) := Module.compHom (U g) (inc).toRingHom
  let _ : IsScalarTower ℂ (U N) (U g) := IsScalarTower.of_algebraMap_smul (by
    intro c v
    change inc (algebraMap ℂ (U N) c) * v = c • v
    rw [AlgHom.commutes, Algebra.smul_def])
  let _ : Module.Free (U N) (U g) := enveloping_free_on_left N
  let ρ' : N →ₗ[ℂ] Module.End ℂ (U g) :=
    (Algebra.lsmul ℂ ℂ (U g)).toLinearMap.comp (ι : N →ₗ⁅ℂ⁆ U N).toLinearMap
  let a : U g ≃ₗ[ℂ] U g :=
    { toLinearMap := envelopingAntipode
      invFun := envelopingAntipode
      left_inv := envelopingAntipode_involutive
      right_inv := envelopingAntipode_involutive }
  let e (j : ℕ) := (swap j).trans (TensorProduct.congr (.refl ℂ _) a)
  have hact (x : N) (v : U g) : a (ρ x v) = ρ' x (a v) := by
    change envelopingAntipode (-(v * ι (x : g))) = inc (ι x) * envelopingAntipode v
    rw [map_neg, envelopingAntipode_mul, envelopingAntipode_ι, neg_mul, neg_neg,
      TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  have he (j : ℕ) :
      exteriorChainMap (LinearMap.id : N →ₗ[ℂ] N) a.toLinearMap j =
        (TensorProduct.congr (.refl ℂ (⋀[ℂ]^j N)) a).toLinearMap := by
    rw [exteriorChainMap, exteriorPower.map_id]
    rfl
  have h (j : ℕ) (v : K (j + 1)) :
      e j (d j v) = boundary ρ' b j (e (j + 1) v) := by
    have hnat := exteriorChainMap_boundary ρ b ρ' b (LinearMap.id : N →ₗ[ℂ] N)
      a.toLinearMap (fun _ _ ↦ rfl) hact
      (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) j
    rw [he, he] at hnat
    simpa only [e, LinearEquiv.trans_apply, inducedEnvelopingChainsSwap_boundary,
      LinearMap.comp_apply, LinearEquiv.coe_coe] using LinearMap.congr_fun hnat (swap (j + 1) v)
  have hex : Function.Exact (boundary ρ' b (n + 1)) (boundary ρ' b n) :=
    absoluteBoundary_exact_of_free (g := N) (M := U g) n
  intro v
  constructor
  · intro hv
    have hv' : boundary ρ' b n (e (n + 1) v) = 0 := by rw [← h n, hv, map_zero]
    obtain ⟨w, hw⟩ := hex (e (n + 1) v) |>.mp hv'
    obtain ⟨z, rfl⟩ := (e (n + 2)).surjective w
    exact ⟨z, (e (n + 1)).injective ((h (n + 1) z).trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (inducedEnvelopingBoundary_sq N n) w

/-- The left-module Chevalley–Eilenberg complex induced from the subalgebra. -/
def inducedEnvelopingComplex : ChainComplex (ModuleCat.{u} (U g)) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of (U g) (K n))
    (fun n ↦ ModuleCat.ofHom (d n))
    (fun n ↦ ModuleCat.hom_ext (inducedEnvelopingBoundary_sq N n))

/-- The induced exterior resolution is augmented to the quotient of its
degree-zero term by the degree-one boundaries. -/
abbrev inducedEnvelopingAugmentationTarget :=
  ModuleCat.of (U g) (K 0 ⧸ LinearMap.range (d 0))


/-- Identification of degree-zero chains with the ambient enveloping algebra. -/
def inducedEnvelopingDegreeZero :
    K 0 ≃ₗ[U g] U g :=
  (TensorProduct.AlgebraTensorModule.congr (.refl (U g) (U g)) (exteriorPower.zeroEquiv ℂ N)).trans
    (TensorProduct.AlgebraTensorModule.rid ℂ (U g) (U g))

private theorem inducedEnvelopingDegreeZero_tmul (v : Fin 0 → N) (a : U g) :
    inducedEnvelopingDegreeZero N (a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 0 v) = a := by
  simp only [inducedEnvelopingDegreeZero, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    exteriorPower.zeroEquiv_ιMulti, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

set_option maxHeartbeats 620000 in
/-- In degree one the boundary multiplies by the subalgebra generator on the right. -/
theorem inducedEnvelopingBoundary_one (v : Fin 1 → N) (a : U g) :
    inducedEnvelopingDegreeZero N (d 0 (a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 1 v)) =
      a * ι (v 0 : g) := by
  have h : swap 0 (d 0 (a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 1 v)) =
      exteriorPower.ιMulti ℂ 0 ((0 : Fin 1).removeNth v) ⊗ₜ[ℂ] (a * ι (v 0 : g)) := by
    rw [inducedEnvelopingChainsSwap_boundary]
    change boundary ρ b 0 (exteriorPower.ιMulti ℂ 1 v ⊗ₜ[ℂ] a) = _
    rw [boundary_apply]
    let f : Cochain N (U g →ₗ[ℂ] Chains N (U g) 0) 0 := universalCochain 0
    change actionDifferential (dualCoefficientAction (E := Chains N (U g) 0) ρ) f v a = _
    rw [actionDifferential_apply, LinearMap.sum_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, dualCoefficientAction_apply, cochainOfMap_apply,
      LinearMap.id_apply, subalgebraEnvelopingChainAction, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      envelopingChainAction_apply, TensorProduct.tmul_neg, neg_neg, f]
    rfl
  have hd : d 0 (a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 1 v) =
      (a * ι (v 0 : g)) ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 0 ((0 : Fin 1).removeNth v) :=
    (swap 0).injective h
  exact (congrArg (inducedEnvelopingDegreeZero N) hd).trans (inducedEnvelopingDegreeZero_tmul N _ _)

/-- The degree-one boundaries identify in degree zero with the left ideal
generated by the subalgebra. -/
theorem inducedEnvelopingBoundary_zero_range :
    LinearMap.range
      (((inducedEnvelopingDegreeZero N).toLinearMap.comp (d 0)).restrictScalars ℂ) =
    Submodule.span ℂ {z : U g | ∃ (x : N) (a : U g), z = a * ι (x : g)} := by
  let S := Submodule.span ℂ {z : U g | ∃ (x : N) (a : U g), z = a * ι (x : g)}
  let f := ((inducedEnvelopingDegreeZero N).toLinearMap.comp (d 0)).restrictScalars ℂ
  refine le_antisymm ?_ ?_
  · change LinearMap.range f ≤ S
    rw [← Submodule.ker_mkQ S, LinearMap.range_le_ker_iff]
    let F := (S.mkQ.comp f).comp (swap 1).symm.toLinearMap
    have hF : F = 0 := by
      apply chainMap_ext
      intro v a
      change S.mkQ (inducedEnvelopingDegreeZero N (d 0 (a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 1 v))) = 0
      rw [inducedEnvelopingBoundary_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨v 0, a, rfl⟩
    apply LinearMap.ext
    intro w
    have hw := LinearMap.congr_fun hF (swap 1 w)
    change S.mkQ (f ((swap 1).symm (swap 1 w))) = 0 at hw
    rw [LinearEquiv.symm_apply_apply] at hw
    exact hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, a, rfl⟩
    exact ⟨a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 1 (fun _ ↦ x), inducedEnvelopingBoundary_one N _ _⟩

open CategoryTheory.Limits in
/-- The induced exterior complex is a free, hence projective, resolution
of the degree-zero quotient by subalgebra boundaries. -/
def inducedEnvelopingProjectiveResolution [FiniteDimensional ℂ g] :
    ProjectiveResolution (inducedEnvelopingAugmentationTarget N) := by
  let J := inducedEnvelopingComplex N
  let Y := inducedEnvelopingAugmentationTarget N
  let ε : J.X 0 ⟶ Y := ModuleCat.ofHom (LinearMap.range (d 0)).mkQ
  have hd (n : ℕ) : J.d (n + 1) n = ModuleCat.ofHom (d n) :=
    ChainComplex.of_d (fun n ↦ ModuleCat.of (U g) (K n))
      (fun n ↦ ModuleCat.ofHom (d n)) n
  have hz : J.d 1 0 ≫ ε = 0 := by
    rw [hd 0]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (LinearMap.range (d 0)).mkQ (d 0 x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  let π := (ChainComplex.toSingle₀Equiv J Y).symm ⟨ε, hz⟩
  refine { complex := J
           projective := fun n ↦ ModuleCat.projective_of_free (Module.Free.chooseBasis (U g) (K n))
           π := π
           quasiIso := ⟨?_⟩ }
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · have hπ : π.f 0 = ε := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      have hExact : (ShortComplex.mk (J.d 1 0) ε hz).Exact := by
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change LinearMap.range (J.d 1 0).hom = LinearMap.ker (LinearMap.range (d 0)).mkQ
        rw [hd 0]
        exact (Submodule.ker_mkQ _).symm
      have hEpi : Epi ε := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
      exact (ShortComplex.exact_and_epi_g_iff_of_iso
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
          (by
            change 𝟙 _ ≫ π.f 0 = ε ≫ 𝟙 _
            simpa only [Category.id_comp, Category.comp_id] using hπ))).mpr ⟨hExact, hEpi⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change LinearMap.range (J.d (n + 2) (n + 1)).hom = LinearMap.ker (J.d (n + 1) n).hom
      rw [hd (n + 1), hd n]
      exact (inducedEnvelopingBoundary_exact N n).linearMap_ker_eq.symm
    · exact ChainComplex.exactAt_succ_single_obj Y n

end ClassicalFPP.LieCochain
