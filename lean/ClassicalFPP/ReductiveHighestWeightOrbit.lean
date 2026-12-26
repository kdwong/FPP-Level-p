import ClassicalFPP.CentralFactorEvaluation
import ClassicalFPP.HighestWeightCentralCharacter
import ClassicalFPP.ReductiveDerivedChamber
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanIdealDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

noncomputable section

open LieAlgebra LieModule UniversalEnvelopingAlgebra Langlands.RealCoveringGroups Langlands.RootData
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [HasCentralRadical ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] [IsTriangularizable ℂ h g]

local notation "S" => derivedSeries ℂ g 1
local notation "b" => h.comap (S).incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ

local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries h

local instance : IsKilling ℂ S := isKilling_derivedSeries

/-- Inclusion of the intersection with the derived ideal into the original Cartan. -/
def derivedCartanIncl : b →ₗ[ℂ] h where
  toFun x := ⟨x.1.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem derived_center_maps_center (z : Z (U S)) :
    inc (S).incl z.val ∈ Z (U g) := by
  let A := center ℂ g
  obtain ⟨e, he⟩ := exists_lieEquiv_prod_of_isCompl_ideals A (S)
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries _ _))
  let f := (envelopingCenterMapOfLieEquiv e) (includeSecondFactorOnCenter (A := A) z)
  have hin : e.toLieHom.comp (LieHom.inr ℂ A (S)) = (S).incl := by
    apply LieHom.ext
    intro x
    change e (0, x) = (x : g)
    rw [he.2]
    simp
  have hf : f.val = inc (S).incl z.val := by
    change ((inc e.toLieHom).comp (inc (LieHom.inr ℂ A (S)))) z.val = _
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, hin]
  exact hf ▸ f.property

omit [IsTriangularizable ℂ h g] in
private theorem derivedPositive_maps_positive (H : h) (Hₛ : b)
    (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (derivedCartanIncl h x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H) :
    (positiveRootSubalgebra (b) Hₛ).toSubmodule ≤
      (positiveRootSubalgebra h H).toSubmodule.comap (S).incl.toLinearMap := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
  by_cases hb : rootSpace (b) (a : b → ℂ) = ⊥
  · rw [hb, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hx
    exact hx.symm ▸ Submodule.zero_mem _
  have hne : a ≠ 0 := by intro hz; simp [hz] at ha
  let β : (b).root := ⟨⟨a, hb⟩, by
    simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show (⟨a, hb⟩ : Weight ℂ (b) (S)).IsNonZero from fun hz ↦ hne (DFunLike.coe_injective hz))⟩
  obtain ⟨α, hα⟩ := e.surjective β
  have hroot (y : b) : a y = α.1 (derivedCartanIncl h y) :=
    (congrArg (fun t : (b).root ↦ t.1 y) hα).symm.trans (he α y)
  have hpos : 0 < (α.1 H).re := by
    rw [← heH α, hα]
    exact ha
  apply Submodule.mem_iSup_of_mem (α.1 : Module.Dual ℂ h)
  apply Submodule.mem_iSup_of_mem hpos
  change (x : g) ∈ rootSpace h (α.1 : h → ℂ)
  apply weightSpace_le_genWeightSpace
  apply (mem_weightSpace_comap_ideal_iff h (S)
    center_sup_derived_toSubmodule (α.1 : Module.Dual ℂ h)
    (root_apply_center_eq_zero h α) x).mp
  apply (mem_weightSpace (M := S) _ _).mpr
  intro y
  change ⁅(y : S), x⁆ = α.1 (derivedCartanIncl h y) • x
  rw [← hroot]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace hx y

omit [IsTriangularizable ℂ h g] in
/-- The positive root algebra of the derived Cartan maps isomorphically
onto the positive root algebra of the original reductive Cartan. -/
theorem derivedPositive_map_eq (H : h) (Hₛ : b)
    (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (derivedCartanIncl h x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H) :
    (positiveRootSubalgebra (b) Hₛ).map (S).incl = positiveRootSubalgebra h H := by
  have hforward : (positiveRootSubalgebra (b) Hₛ).map (S).incl ≤ positiveRootSubalgebra h H := by
    rintro _ ⟨x, hx, rfl⟩
    exact derivedPositive_maps_positive h H Hₛ e he heH hx
  refine le_antisymm hforward ?_
  change (positiveRootSubalgebra h H).toSubmodule ≤
    ((positiveRootSubalgebra (b) Hₛ).map (S).incl).toSubmodule
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup₂_le fun a ha x hx ↦ ?_
  by_cases hz : rootSpace h (a : h → ℂ) = ⊥
  · rw [hz] at hx
    change x ∈ (⊥ : Submodule ℂ g) at hx
    rw [Submodule.mem_bot] at hx
    exact hx.symm ▸ zero_mem _
  have ha₀ : a ≠ 0 := by
    intro hzero
    simp only [hzero, LinearMap.zero_apply, Complex.zero_re, lt_irrefl] at ha
  let w : Weight ℂ h g := ⟨a, hz⟩
  have hw : w.IsNonZero := fun hzero ↦ ha₀ (DFunLike.coe_injective hzero)
  let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  let z : S := ⟨x, rootSpace_le_derivedSeries h a (h.isNonZero_coe_root α) hx⟩
  have hz' : z ∈ rootSpace (b) ((e α).1 : b → ℂ) := by
    have he' : ((e α).1 : b → ℂ) = fun t ↦ a (derivedCartanIncl h t) := funext (he α)
    rw [he']
    exact mem_rootSpace_comap_ideal_of_mem h (S) center_sup_derived_toSubmodule a z hx
  have hzpos : z ∈ positiveRootSubalgebra (b) Hₛ := by
    apply LieSubmodule.mem_iSup_of_mem (e α).1.toLinear
    exact LieSubmodule.mem_iSup_of_mem (show 0 < ((e α).1 Hₛ).re by rw [heH]; exact ha) hz'
  have hzpos' : z ∈ (positiveRootSubalgebra (b) Hₛ).toSubmodule := hzpos
  refine ⟨z, ?_, rfl⟩
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule] at hzpos'
  exact hzpos'

omit [IsTriangularizable ℂ h g] in
private theorem derivedHighest_center {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (U g) V] [IsScalarTower ℂ (U g) V] [SMulCommClass (U g) ℂ V]
    (H : h) (C : PositiveCartan (S)) (i : C.h →ₗ[ℂ] h)
    (hi : ∀ x : C.h, ((i x : h) : g) = ((x : S) : g))
    (hp : ∀ x : positiveRootSubalgebra C.h C.positiveElement,
      ((x : S) : g) ∈ positiveRootSubalgebra h H)
    (μ : Module.Dual ℂ h) (v : V)
    (hv : ∀ x : h, ι (x : g) • v = μ x • v)
    (hn : ∀ x : positiveRootSubalgebra h H, ι (x : g) • v = 0)
    (z : Z (U S)) :
    inc (S).incl z.val • v = C.oppositeChamber.centralCharacter (μ.comp i + C.rho) z • v := by
  let k := inc (S).incl
  let _ : Module (U S) V := Module.compHom V k.toRingHom
  let _ : IsScalarTower ℂ (U S) V := IsScalarTower.of_algebraMap_smul (by
    intro c x
    change k (algebraMap ℂ (U S) c) • x = c • x
    rw [k.commutes, IsScalarTower.algebraMap_smul])
  let _ : SMulCommClass (U S) ℂ V := ⟨fun a c x ↦ smul_comm (k a) c x⟩
  exact C.centralCharacter_smul_of_highestWeight (μ.comp i) v (fun x ↦ by
    change k (ι (x : S)) • v = μ (i x) • v
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    change ι (((x : S) : g)) • v = μ (i x) • v
    rw [← hi x]
    exact hv (i x)) (fun x ↦ by
      change k (ι (x : S)) • v = 0
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      exact hn ⟨(x : S), hp x⟩) z

/-- Two highest vectors for the same reductive Cartan chamber on which the
enveloping centre acts by the same scalars have Weyl-conjugate shifted
weights on the derived Cartan and equal weights on the Lie algebra centre. -/
theorem highestWeights_sameDerivedWeylOrbit
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Module (U g) V] [IsScalarTower ℂ (U g) V] [SMulCommClass (U g) ℂ V]
    [Module (U g) W] [IsScalarTower ℂ (U g) W] [SMulCommClass (U g) ℂ W]
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (μ ν : Module.Dual ℂ h) (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hμ : ∀ x : h, ι (x : g) • v = μ x • v)
    (hν : ∀ x : h, ι (x : g) • w = ν x • w)
    (hvp : ∀ x : positiveRootSubalgebra h H, ι (x : g) • v = 0)
    (hwp : ∀ x : positiveRootSubalgebra h H, ι (x : g) • w = 0)
    (hZ : ∀ z : Z (U g), ∃ c : ℂ, z.val • v = c • v ∧ z.val • w = c • w) :
    let R := IsKilling.rootSystem (b)
    let ρ := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H).re),
      (α.1 : Module.Dual ℂ h)
    (∃ s : R.weylGroup, (ν + ρ).comp (derivedCartanIncl h) =
      s.val.weightEquiv R R ((μ + ρ).comp (derivedCartanIncl h))) ∧
    ∀ x : h, (x : g) ∈ center ℂ g → ν x = μ x := by
  classical
  let i := derivedCartanIncl h
  obtain ⟨Hₛ, e, he, heH⟩ := exists_derivedElement_rootComparison h H
  let C : PositiveCartan (S) :=
    ⟨(b), Hₛ, fun β ↦ by
      obtain ⟨α, rfl⟩ := e.surjective β
      rw [heH]
      exact hreg α⟩
  have hp (x : positiveRootSubalgebra C.h C.positiveElement) :
      ((x : S) : g) ∈ positiveRootSubalgebra h H :=
    derivedPositive_maps_positive h H Hₛ e he heH x.property
  let ρ := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H).re),
      (α.1 : Module.Dual ℂ h)
  have hρ : ρ.comp i = C.rho := by
    apply LinearMap.ext
    intro x
    simp only [ρ, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, PositiveCartan.rho,
      Finset.sum_filter]
    congr 1
    apply Fintype.sum_equiv e
    intro α
    have hpos : 0 < ((e α).1 C.positiveElement).re ↔ 0 < (α.1 H).re := by
      change 0 < ((e α).1 Hₛ).re ↔ _
      rw [heH]
    by_cases hα : 0 < (α.1 H).re
    · rw [if_pos hα, if_pos (hpos.mpr hα)]
      exact (he α x).symm
    · rw [if_neg hα, if_neg (fun hz ↦ hα (hpos.mp hz))]
      rfl
  have hχ : C.oppositeChamber.centralCharacter (ν.comp i + C.rho) =
      C.oppositeChamber.centralCharacter (μ.comp i + C.rho) := by
    ext z
    obtain ⟨c, hcV, hcW⟩ := hZ ⟨inc (S).incl z.val, derived_center_maps_center z⟩
    have hcv := derivedHighest_center h H C i (fun _ ↦ rfl) hp μ v hμ hvp z
    have hcw := derivedHighest_center h H C i (fun _ ↦ rfl) hp ν w hν hwp z
    exact (smul_left_injective ℂ hw (hcw.symm.trans hcW)).trans
      (smul_left_injective ℂ hv (hcv.symm.trans hcV)).symm
  obtain ⟨s, hs⟩ := (C.oppositeChamber.centralCharacter_eq_iff _ _).mp hχ
  refine ⟨⟨s, ?_⟩, ?_⟩
  · rw [LinearMap.add_comp, LinearMap.add_comp, hρ]
    exact hs
  · intro x hx
    have hz : ι (x : g) ∈ Z (U g) := by
      apply (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ g).mpr
      intro y
      have hc : ⁅(x : g), y⁆ = 0 := by
        rw [← lie_skew, (mem_maxTrivSubmodule ℂ g g (x : g)).mp hx y, neg_zero]
      rw [← LieHom.map_lie, hc, map_zero]
    obtain ⟨c, hcv, hcw⟩ := hZ ⟨ι (x : g), hz⟩
    exact (smul_left_injective ℂ hw ((hν x).symm.trans hcw)).trans
      (smul_left_injective ℂ hv ((hμ x).symm.trans hcv)).symm

end ClassicalFPP.PositiveCartan
