import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedPBW
import ClassicalFPP.FinsuppFilteredGraded
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra Module
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {g V : Type u} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (p k : LieSubalgebra ℂ g)

local notation "c" => k.comap p.incl

/-- A complement to the compact parabolic in the parabolic has trivial
intersection with the compact algebra, and together they span the sum
of the parabolic and compact Lie algebras. -/
theorem parabolicComplement_map_sup (A : Submodule ℂ p)
    (hA : IsCompl A (c).toSubmodule) :
    let A₀ := A.map p.incl.toLinearMap
    Disjoint A₀ k.toSubmodule ∧ A₀ ⊔ k.toSubmodule = p.toSubmodule ⊔ k.toSubmodule := by
  let A₀ := A.map p.incl.toLinearMap
  have hA₀ : A₀ ≤ p.toSubmodule := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨y, hy, rfl⟩ hk
    have hy₀ := (Submodule.disjoint_def.mp hA.disjoint) y hy hk
    exact congrArg p.incl hy₀
  · apply le_antisymm (sup_le_sup hA₀ le_rfl)
    refine sup_le ?_ le_sup_right
    intro x hx
    let y : p := ⟨x, hx⟩
    have hy : y ∈ A ⊔ (c).toSubmodule := by rw [hA.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    exact Submodule.mem_sup.mpr
      ⟨p.incl a, ⟨a, ha, rfl⟩, p.incl b, hb, congrArg Subtype.val hab⟩

/-- Two successive choices of complements give the two noncompact
blocks of an ordered basis for the ambient induced module. -/
theorem isCompl_parabolicAndTransverse_compact (A : Submodule ℂ p) (W : Submodule ℂ g)
    (hA : IsCompl A (c).toSubmodule)
    (hW : IsCompl W (p.toSubmodule ⊔ k.toSubmodule)) :
    let A₀ := A.map p.incl.toLinearMap
    Disjoint W A₀ ∧ IsCompl (W ⊔ A₀) k.toSubmodule := by
  let A₀ := A.map p.incl.toLinearMap
  obtain ⟨hd, hsum⟩ := parabolicComplement_map_sup p k A hA
  have hW' : IsCompl W (A₀ ⊔ k.toSubmodule) := hsum.symm ▸ hW
  exact ⟨hW'.disjoint.mono_right le_sup_left, hd.isCompl_sup_left_of_isCompl_sup_right hW'⟩

section OrderedCoordinates

variable {I J K : Type u} [LinearOrder I] [LinearOrder J] [instK : LinearOrder K]
  {A W N : Submodule ℂ g}
  (bA : Basis I ℂ A) (bW : Basis J ℂ W) (bk : Basis K ℂ k)
  (s : (A × W) ≃ₗ[ℂ] N)
  (hs : ∀ (a : A) (w : W), (s (a, w) : g) = (a : g) + (w : g))
  (hN : IsCompl N k.toSubmodule)
  (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)

private def sumExponent : ((I →₀ ℕ) × (J →₀ ℕ)) ≃ (I ⊕ₗ J →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.domCongr toLex).toEquiv

private theorem sumExponent_apply (α : I →₀ ℕ) (β : J →₀ ℕ) :
    sumExponent (α, β) = α.mapDomain Sum.inlₗ + β.mapDomain Sum.inrₗ := by
  ext x
  obtain ⟨i | j, rfl⟩ := toLex.surjective x
  · simp only [sumExponent, Equiv.trans_apply, Finsupp.coe_add, Pi.add_apply]
    simp [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_apply (f := Sum.inlₗ (β := J))
      (toLex.injective.comp Sum.inl_injective) α i]
  · simp only [sumExponent, Equiv.trans_apply, Finsupp.coe_add, Pi.add_apply]
    simp [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_apply (f := Sum.inrₗ (α := I))
      (toLex.injective.comp Sum.inr_injective) β j]

private theorem sort_sumExponent (α : I →₀ ℕ) (β : J →₀ ℕ) :
    (sumExponent (α, β)).toMultiset.sort (· ≤ ·) =
      (α.toMultiset.sort (· ≤ ·)).map Sum.inlₗ ++ (β.toMultiset.sort (· ≤ ·)).map Sum.inrₗ := by
  have hle : ∀ a ∈ α.toMultiset.map Sum.inlₗ, ∀ b ∈ β.toMultiset.map (Sum.inrₗ (α := I)), a ≤ b := by
    simp only [Multiset.mem_map]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    exact Sum.Lex.inl_le_inr i j
  rw [sumExponent_apply, Finsupp.toMultiset_add, ← Finsupp.toMultiset_map, ← Finsupp.toMultiset_map,
    Multiset.sort_add _ hle,
    Multiset.map_sort Sum.inlₗ α.toMultiset (fun a b : I ↦ a ≤ b)
      (fun a b : I ⊕ₗ J ↦ a ≤ b) (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm),
    Multiset.map_sort Sum.inrₗ β.toMultiset (fun a b : J ↦ a ≤ b)
      (fun a b : I ⊕ₗ J ↦ a ≤ b) (fun _ _ _ _ ↦ Sum.Lex.inr_le_inr_iff.symm)]

local notation:max "monA" α:arg => pbwMonomial ℂ g (fun i ↦ (bA i : g)) ((α).toMultiset.sort (· ≤ ·))
local notation:max "monW" β:arg => pbwMonomial ℂ g (fun j ↦ (bW j : g)) ((β).toMultiset.sort (· ≤ ·))
local notation "X" => compactLieInducedModule k d
local notation "vgen" => compactLieInducedGenerator k d

include instK bk s hs hN in
/-- Ordered coordinates in the ambient Lie-induced module, with the
parabolic complement first and the transverse complement second. The
original Poincaré–Birkhoff–Witt filtration uses the sum of the degrees. -/
theorem exists_compactLieInduced_twoBlockPBW :
    ∃ E : X ≃ₗ[ℂ] (((I →₀ ℕ) × (J →₀ ℕ)) →₀ V),
      (∀ α β v, E ((monA α * monW β) • vgen v) = Finsupp.single (α, β) v) ∧
      ∀ n x, x ∈ compactLieInducedFiltration k d n ↔
        ∀ ab ∈ (E x).support, ab.1.degree + ab.2.degree ≤ n := by
  classical
  let b : Basis (I ⊕ₗ J) ℂ N := ((bA.prod bW).map s).reindex toLex
  have hleft (i : I) : (b (Sum.inlₗ i) : g) = (bA i : g) := by
    simp only [b, Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
      Basis.map_apply, Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl, hs, ZeroMemClass.coe_zero, add_zero]
  have hright (j : J) : (b (Sum.inrₗ j) : g) = (bW j : g) := by
    simp only [b, Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
      Basis.map_apply, Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr, hs, ZeroMemClass.coe_zero, zero_add]
  obtain ⟨e, he, hdeg⟩ := exists_compactLieInduced_PBW_equiv k d N hN b bk
  let E := e.trans (Finsupp.domLCongr (R := ℂ) sumExponent.symm)
  refine ⟨E, ?_, ?_⟩
  · intro α β v
    have hm : pbwMonomial ℂ g (fun i ↦ (b i : g))
        ((sumExponent (α, β)).toMultiset.sort (· ≤ ·)) = monA α * monW β := by
      rw [sort_sumExponent, pbwMonomial_append]
      simp only [pbwMonomial_def, List.map_map, Function.comp_def, hleft, hright]
    rw [← hm]
    change (Finsupp.domLCongr (R := ℂ) sumExponent.symm) (e (_ • vgen v)) = _
    rw [he, Finsupp.domLCongr_single, Equiv.symm_apply_apply]
  · intro n x
    rw [hdeg]
    have hdegree (ab : (I →₀ ℕ) × (J →₀ ℕ)) :
        (sumExponent ab).degree = ab.1.degree + ab.2.degree := by
      rcases ab with ⟨α, β⟩
      rw [sumExponent_apply, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]
    have hmem (ab : (I →₀ ℕ) × (J →₀ ℕ)) :
        ab ∈ (E x).support ↔ sumExponent ab ∈ (e x).support := by
      simp [E, Finsupp.mem_support_iff, Finsupp.domLCongr_apply]
    constructor
    · intro h ab hab
      exact hdegree ab ▸ h (sumExponent ab) ((hmem ab).mp hab)
    · intro h γ hγ
      obtain ⟨ab, rfl⟩ := sumExponent.surjective γ
      rw [hdegree]
      exact h ab ((hmem ab).mpr hγ)

end OrderedCoordinates

/-- The two-block coordinates for the actual restriction of an induced
module can be formed using any relative parabolic basis and any
complement to the sum of the parabolic and compact Lie algebras. -/
theorem exists_parabolicCompactTwoBlockPBW
    {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    (A : Submodule ℂ p) (hA : IsCompl A (c).toSubmodule) (bA : Basis I ℂ A)
    (W : Submodule ℂ g) (hW : IsCompl W (p.toSubmodule ⊔ k.toSubmodule)) (bW : Basis J ℂ W)
    (bk : Basis K ℂ k) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V) :
    let monP (a : I →₀ ℕ) := pbwMonomial ℂ p (fun i ↦ (bA i : p)) (a.toMultiset.sort (· ≤ ·))
    let monW (b : J →₀ ℕ) := pbwMonomial ℂ g (fun j ↦ (bW j : g)) (b.toMultiset.sort (· ≤ ·))
    ∃ E : compactLieInducedModule k d ≃ₗ[ℂ] (((I →₀ ℕ) × (J →₀ ℕ)) →₀ V),
      (∀ a b v, E ((TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl (monP a) * monW b) •
        compactLieInducedGenerator k d v) = Finsupp.single (a, b) v) ∧
      ∀ n x, x ∈ compactLieInducedFiltration k d n ↔
        ∀ ab ∈ (E x).support, ab.1.degree + ab.2.degree ≤ n := by
  intro monP monW
  let A₀ := A.map p.incl.toLinearMap
  let N := A₀ ⊔ W
  obtain ⟨hd, hn⟩ := isCompl_parabolicAndTransverse_compact p k A W hA hW
  have hN : IsCompl N k.toSubmodule := by simpa only [N, sup_comm] using hn
  let L := (A₀.subtype.coprod W.subtype).codRestrict N (fun a ↦
    Submodule.mem_sup.mpr ⟨a.1.val, a.1.property, a.2.val, a.2.property, rfl⟩)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨a,w⟩ h
    have h' : (a : g) + (w : g) = 0 := congrArg Subtype.val h
    have ha : (a : g) ∈ W := by
      rw [eq_neg_of_add_eq_zero_left h']
      exact W.neg_mem w.property
    have ha' : (a : g) = 0 := (Submodule.disjoint_def.mp hd.symm) a.val a.property ha
    have hw' : (w : g) = 0 := by simpa only [ha', zero_add] using h'
    exact Prod.ext (Subtype.ext ha') (Subtype.ext hw')
  have hs : Function.Surjective L := by
    intro x
    obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.mp x.property
    exact ⟨(⟨a, ha⟩, ⟨w, hw⟩), Subtype.ext h⟩
  let e := LinearEquiv.ofBijective L ⟨hi, hs⟩
  let eA := Submodule.equivMapOfInjective p.incl.toLinearMap (fun _ _ e ↦ Subtype.ext e) A
  obtain ⟨E, hE, hdeg⟩ := exists_compactLieInduced_twoBlockPBW k (bA.map eA) bW bk e
    (fun a w ↦ rfl) hN d
  refine ⟨E, ?_, hdeg⟩
  intro a b v
  have hp : TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl (monP a) =
      pbwMonomial ℂ g (fun i ↦ ((bA.map eA) i : g)) (a.toMultiset.sort (· ≤ ·)) := by
    rw [show monP a = pbwMonomial ℂ p (fun i ↦ (bA i : p)) _ from rfl, map_pbwMonomial]
    rfl
  rw [hp]
  exact hE a b v

end ClassicalFPP
