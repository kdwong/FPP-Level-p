import ClassicalFPP.RelativeGradedKoszul
import ClassicalFPP.LowestWeightCentralCharacter
import Mathlib.LinearAlgebra.DirectSum.Finsupp

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
private abbrev absoluteBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
local notation "b" => absoluteBracket (g := g)
local notation "ρ" => envelopingChainAction (g := g)

local instance absoluteEnvelopingChainsAddCommGroup (n : ℕ) :
    AddCommGroup (Chains g U n) := TensorProduct.addCommGroup

omit [FiniteDimensional ℂ g] in
private theorem absoluteRelations_eq_bot (n : ℕ) :
    relativeChainRelations ρ b (⊥ : Submodule ℂ g) n = ⊥ := by
  have hz (x : (⊥ : Submodule ℂ g)) : (x : g) = 0 := (Submodule.mem_bot ℂ).mp x.property
  refine le_antisymm ?_ bot_le
  rw [relativeChainRelations, sup_le_iff, iSup_le_iff]
  constructor
  · intro x
    have h₀ : diagonalChainAction ρ b (0 : g) n = 0 := by
      apply chainMap_ext
      intro v u
      simp [diagonalChainAction, exteriorAction_apply, AlternatingMap.map_update_zero]
    rw [hz x, h₀, LinearMap.range_zero]
  · cases n with
    | zero => exact le_rfl
    | succ n =>
      rw [horizontalChainRelations, iSup_le_iff]
      intro x
      have h₀ : chainInsertion (0 : g) n = (0 : Chains g U n →ₗ[ℂ] Chains g U (n + 1)) := by
        apply chainMap_ext
        intro v u
        have h := (exteriorPower.ιMulti ℂ (n + 1)).map_coord_zero
          (m := Matrix.vecCons (0 : g) v) 0 rfl
        rw [chainInsertion_apply, h, TensorProduct.zero_tmul, LinearMap.zero_apply]
      rw [hz x, h₀, LinearMap.range_zero]

/-- The ordinary Chevalley–Eilenberg chains with enveloping coefficients,
acting by negative right multiplication, are exact in all positive degrees. -/
theorem absoluteEnvelopingBoundary_exact (n : ℕ) :
    Function.Exact (boundary ρ b (n + 1)) (boundary ρ b n) := by
  let H : LieSubalgebra ℂ g := ⊥
  let R (j : ℕ) := relativeChainRelations ρ b H.toSubmodule j
  let d := relativeBoundary ρ b H.toSubmodule (fun x y ↦ (lie_skew y x).symm)
    envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z)
  have hR (j : ℕ) : R j = ⊥ := absoluteRelations_eq_bot j
  have hinj (j : ℕ) : Function.Injective (R j).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hR]
  have he : Function.Exact (d (n + 1)) (d n) := relativeEnveloping_exact_of_finiteDimensional H n
  intro z
  constructor
  · intro hz
    have hc : d n ((R (n + 1)).mkQ z) = 0 := by
      change (R n).mkQ (boundary ρ b n z) = 0
      rw [hz, map_zero]
    obtain ⟨y, hy⟩ := (he ((R (n + 1)).mkQ z)).mp hc
    obtain ⟨w, rfl⟩ := (R (n + 2)).mkQ_surjective y
    exact ⟨w, hinj (n + 1) hy⟩
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun
      (boundary_square_zero ρ b (n := n) (fun x y ↦ (lie_skew y x).symm)
        envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z)) y

private abbrev leftRegularAction : g →ₗ[ℂ] Module.End ℂ U :=
  (Algebra.lsmul ℂ ℂ U).toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

/-- Ordinary Chevalley–Eilenberg homology with the left regular enveloping
module vanishes in positive degrees. -/
theorem absoluteLeftRegularBoundary_exact (n : ℕ) :
    Function.Exact (boundary leftRegularAction b (n + 1)) (boundary leftRegularAction b n) := by
  let a : U ≃ₗ[ℂ] U :=
    { toLinearMap := envelopingAntipode
      invFun := envelopingAntipode
      left_inv := envelopingAntipode_involutive
      right_inv := envelopingAntipode_involutive }
  let e (j : ℕ) : Chains g U j ≃ₗ[ℂ] Chains g U j := TensorProduct.congr (.refl ℂ _) a
  have ha (x : g) (u : U) : a (ρ x u) = leftRegularAction x (a u) := by
    change envelopingAntipode (-(u * UniversalEnvelopingAlgebra.ι ℂ x)) =
      UniversalEnvelopingAlgebra.ι ℂ x * envelopingAntipode u
    rw [map_neg, envelopingAntipode_mul, envelopingAntipode_ι, neg_mul, neg_neg]
  have he (j : ℕ) : exteriorChainMap (LinearMap.id : g →ₗ[ℂ] g) a.toLinearMap j =
      (e j).toLinearMap := by
    rw [exteriorChainMap, exteriorPower.map_id]
    rfl
  have h (j : ℕ) (v : Chains g U (j + 1)) :
      e j (boundary ρ b j v) = boundary leftRegularAction b j (e (j + 1) v) := by
    have q := exteriorChainMap_boundary ρ b leftRegularAction b
      (LinearMap.id : g →ₗ[ℂ] g) a.toLinearMap (fun _ _ ↦ rfl) ha
      (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) j
    rw [he, he] at q
    exact LinearMap.congr_fun q v
  intro z
  obtain ⟨v, rfl⟩ := (e (n + 1)).surjective z
  rw [← h n, (e n).map_eq_zero_iff]
  constructor
  · intro hv
    obtain ⟨w, rfl⟩ := (absoluteEnvelopingBoundary_exact n v).mp hv
    exact ⟨e (n + 2) w, (h (n + 1) w).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := (e (n + 2)).surjective w
    exact (absoluteEnvelopingBoundary_exact n v).mpr ⟨y, (e (n + 1)).injective
      ((h (n + 1) y).trans hw)⟩

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (UniversalEnvelopingAlgebra ℂ g) M]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) M]

private abbrev moduleLieAction : g →ₗ[ℂ] Module.End ℂ M :=
  (Algebra.lsmul ℂ ℂ M).toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

local instance absoluteFreeChainsAddCommGroup (n : ℕ) :
    AddCommGroup (Chains g M n) := TensorProduct.addCommGroup

/-- Ordinary Lie algebra homology vanishes in positive degrees for coefficients
free as a module over the enveloping algebra. -/
theorem absoluteBoundary_exact_of_free [Module.Free U M] (n : ℕ) :
    Function.Exact (boundary (moduleLieAction (M := M)) b (n + 1))
      (boundary (moduleLieAction (M := M)) b n) := by
  classical
  let I := Module.Free.ChooseBasisIndex U M
  let e := (Module.Free.chooseBasis U M).repr
  let E (j : ℕ) : Chains g M j ≃ₗ[ℂ] (I →₀ Chains g U j) :=
    (TensorProduct.congr (.refl ℂ _) (e.restrictScalars ℂ)).trans
      (TensorProduct.finsuppRight ℂ ℂ (⋀[ℂ]^j g) U I)
  let p (i : I) : M →ₗ[U] U := (Finsupp.lapply i).comp e.toLinearMap
  let f (i : I) := exteriorChainMap (LinearMap.id : g →ₗ[ℂ] g) ((p i).restrictScalars ℂ)
  have hc (j : ℕ) (x : Chains g M j) (i : I) : E j x i = f i j x := by
    have h : (Finsupp.lapply i).comp (E j).toLinearMap = f i j := by
      apply TensorProduct.ext'
      intro v w
      simp only [E, f, exteriorChainMap, exteriorPower.map_id, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      exact TensorProduct.finsuppRight_apply_tmul_apply (R := ℂ) (S := ℂ) v (e w) i
    exact LinearMap.congr_fun h x
  let d := boundary (moduleLieAction (M := M)) b
  let d₀ := boundary leftRegularAction b
  have hd (j : ℕ) (x : Chains g M (j + 1)) (i : I) :
      E j (d j x) i = d₀ j (E (j + 1) x i) := by
    rw [hc, hc]
    have h := exteriorChainMap_boundary (moduleLieAction (M := M)) b leftRegularAction b
      (LinearMap.id : g →ₗ[ℂ] g) ((p i).restrictScalars ℂ) (fun _ _ ↦ rfl)
      (fun a v ↦ (p i).map_smul (UniversalEnvelopingAlgebra.ι ℂ a) v)
      (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) j
    exact LinearMap.congr_fun h x
  intro v
  constructor
  · intro hv
    let z := E (n + 1) v
    have hz (i : I) : d₀ n (z i) = 0 := by
      change d₀ n (E (n + 1) v i) = 0
      rw [← hd, hv, map_zero, Finsupp.zero_apply]
    choose y hy using fun i ↦ (absoluteLeftRegularBoundary_exact n (z i)).mp (hz i)
    let w := Finsupp.onFinset z.support (fun i ↦ if i ∈ z.support then y i else 0) (by
      intro i hi
      by_contra h
      exact hi (if_neg h))
    refine ⟨(E (n + 2)).symm w, (E (n + 1)).injective ?_⟩
    ext i
    change E (n + 1) (d (n + 1) ((E (n + 2)).symm w)) i = z i
    rw [hd, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
    by_cases hi : i ∈ z.support
    · rw [if_pos hi]
      exact hy i
    · rw [if_neg hi, map_zero, Finsupp.notMem_support_iff.mp hi]
  · rintro ⟨w, rfl⟩
    apply (E n).injective
    ext i
    change E n (d n (d (n + 1) w)) i = E n 0 i
    rw [hd, hd, map_zero, Finsupp.zero_apply]
    exact (absoluteLeftRegularBoundary_exact n _).mpr ⟨E (n + 2) w i, rfl⟩

end ClassicalFPP.LieCochain
