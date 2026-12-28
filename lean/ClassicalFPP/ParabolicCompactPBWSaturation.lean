import ClassicalFPP.ParabolicCompactPBWCoordinates
import ClassicalFPP.EnvelopingPBWPair

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra Module

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {g V : Type u} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (p k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "X" => compactLieInducedModule k d
local notation:max "P" n:arg => compactLieInducedFiltration k d n

/-- Saturating the usual Poincaré–Birkhoff–Witt filtration by the action
of the parabolic enveloping algebra. -/
def parabolicInducedFiltration (n : ℕ) : Submodule ℂ X :=
  Submodule.span ℂ { y | ∃ (a : U p) (x : X), x ∈ P n ∧ y = inc p.incl a • x }

local notation:max "F" n:arg => parabolicInducedFiltration p k d n

theorem inducedFiltration_le_parabolicInducedFiltration (n : ℕ) : P n ≤ F n := by
  intro x hx
  exact Submodule.subset_span ⟨1, x, hx, by rw [map_one, one_smul]⟩

theorem parabolicInducedFiltration_mono : Monotone (parabolicInducedFiltration p k d) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro _ ⟨a, x, hx, rfl⟩
  exact ⟨a, x, compactLieInducedFiltration_mono k d hnm hx, rfl⟩

theorem parabolicInducedFiltration_stable (n : ℕ) (a : U p) {x : X} (hx : x ∈ F n) :
    inc p.incl a • x ∈ F n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨a * b, y, hy, by rw [map_mul, mul_smul]⟩
  | zero => rw [smul_zero]; exact (F n).zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact (F n).add_mem hx hy
  | smul t x _ hx => rw [smul_comm]; exact (F n).smul_mem t hx

theorem iSup_parabolicInducedFiltration : (⨆ n, F n) = ⊤ := by
  apply top_unique
  rw [← iSup_compactLieInducedFiltration k d]
  exact iSup_mono (inducedFiltration_le_parabolicInducedFiltration p k d)

private def compactParabolicToCompact : (k.comap p.incl) →ₗ⁅ℂ⁆ k where
  toFun x := ⟨x.val.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} ↦ rfl

/-- The ordinary induced filtration is invariant under the entire
compact Lie algebra and its enveloping algebra. -/
theorem compactEnveloping_preserves_compactLieInducedFiltration
    (n : ℕ) (a : U k) (x : X) (hx : x ∈ P n) : inc k.incl a • x ∈ P n := by
  revert x
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» z =>
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, rfl⟩ := hx
      let b := UniversalEnvelopingAlgebra.ι ℂ (z : g)
      have hv : b • compactLieInducedGenerator k d v = compactLieInducedGenerator k d (d z v) := by
        rw [← show inc k.incl (UniversalEnvelopingAlgebra.ι ℂ z) = b from map_ι ℂ k.incl z,
          compactLieInducedGenerator_balanced, UniversalEnvelopingAlgebra.lift_ι_apply]
      have h₁ : (b * u - u * b) • compactLieInducedGenerator k d v ∈ P n :=
        Submodule.subset_span ⟨_, Representations.envelopingAdjoint_mem_pbw (z : g) n u hu, v, rfl⟩
      have h₂ : u • compactLieInducedGenerator k d (d z v) ∈ P n :=
        Submodule.subset_span ⟨u, hu, _, rfl⟩
      rw [map_ι, ← mul_smul]
      change (b * u) • compactLieInducedGenerator k d v ∈ P n
      have he : (b * u) • compactLieInducedGenerator k d v =
          (b * u - u * b) • compactLieInducedGenerator k d v +
            u • compactLieInducedGenerator k d (d z v) := by
        rw [← hv, ← mul_smul, ← add_smul, sub_add_cancel]
      rw [he]
      exact (P n).add_mem h₁ h₂
    | zero => simp only [smul_zero, Submodule.zero_mem]
    | add x y _ _ hx hy => rw [smul_add]; exact (P n).add_mem hx hy
    | smul t x _ hx => rw [smul_comm]; exact (P n).smul_mem t hx
  | algebraMap t =>
    intro x hx
    rw [(inc k.incl).commutes, IsScalarTower.algebraMap_smul]
    exact (P n).smul_mem t hx
  | add a b ha hb =>
    intro x hx
    rw [map_add, add_smul]
    exact (P n).add_mem (ha x hx) (hb x hx)
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, mul_smul]
    exact ha _ (hb x hx)

private theorem mem_of_finsupp_components
    {ι M N : Type u} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : (ι →₀ M) →ₗ[ℂ] N) (S : Submodule ℂ N) (z : ι →₀ M)
    (hz : ∀ a ∈ z.support, e (Finsupp.single a (z a)) ∈ S) : e z ∈ S := by
  classical
  rw [← z.sum_single, Finsupp.sum, map_sum]
  exact Submodule.sum_mem S hz

section Coordinates

variable {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]
  (A : Submodule ℂ p) (bA : Basis I ℂ A) (hA : IsCompl A (k.comap p.incl).toSubmodule)
  (bc : Basis K ℂ (k.comap p.incl)) (W : Submodule ℂ g) (bW : Basis J ℂ W)

local notation:max "monP" a:arg =>
  pbwMonomial ℂ p (fun i ↦ (bA i : p)) ((a : I →₀ ℕ).toMultiset.sort (· ≤ ·))
local notation:max "monW" b:arg =>
  pbwMonomial ℂ g (fun j ↦ (bW j : g)) ((b : J →₀ ℕ).toMultiset.sort (· ≤ ·))
local notation "gen" => compactLieInducedGenerator k d

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
include K hA bc in
/-- The saturated filtration depends exactly on the degree in the
transverse coordinates. This follows from the ordinary filtration,
the relative enveloping basis of the parabolic, and preservation of
the ordinary filtration by the compact Lie algebra. -/
theorem parabolicInducedFiltration_eq_twoBlockSupport
    (E : X ≃ₗ[ℂ] (((I →₀ ℕ) × (J →₀ ℕ)) →₀ V))
    (he : ∀ a b v, E ((inc p.incl (monP a) * monW b) • gen v) = Finsupp.single (a, b) v)
    (hdeg : ∀ n x, x ∈ P n ↔ ∀ ab ∈ (E x).support, ab.1.degree + ab.2.degree ≤ n) (n : ℕ) :
    F n = (finsuppDegreeBound (fun ab : (I →₀ ℕ) × (J →₀ ℕ) ↦ ab.2.degree) n).comap
      E.toLinearMap := by
  classical
  let M (n : ℕ) := (finsuppDegreeBound (fun ab : (I →₀ ℕ) × (J →₀ ℕ) ↦ ab.2.degree) n).comap
    E.toLinearMap
  have hmem (n : ℕ) (x : X) : x ∈ M n ↔ ∀ ab ∈ (E x).support, ab.2.degree ≤ n := Iff.rfl
  have hs (a : I →₀ ℕ) (b : J →₀ ℕ) (v : V) :
      E.symm (Finsupp.single (a, b) v) = (inc p.incl (monP a) * monW b) • gen v :=
    E.symm_apply_eq.mpr (he a b v).symm
  have hW (b : J →₀ ℕ) (v : V) : monW b • gen v ∈ P b.degree := by
    apply Submodule.subset_span
    refine ⟨monW b, ?_, v, rfl⟩
    simpa only [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree] using
      pbwMonomial_mem_pbwFiltration ℂ g (fun j ↦ (bW j : g)) (b.toMultiset.sort (· ≤ ·))
  have hMF (n : ℕ) : M n ≤ F n := by
    intro x hx
    rw [← E.symm_apply_apply x]
    apply mem_of_finsupp_components E.symm.toLinearMap (F n) (E x)
    rintro ⟨a, b⟩ hab
    rw [LinearEquiv.coe_coe, hs, mul_smul]
    apply Submodule.subset_span
    exact ⟨monP a, monW b • gen (E x (a, b)),
      compactLieInducedFiltration_mono k d ((hmem n x).mp hx _ hab) (hW b _), rfl⟩
  change F n = M n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine le_antisymm ?_ (hMF n)
    change Submodule.span ℂ {y | ∃ (a : U p) (x : X), x ∈ P n ∧ y = inc p.incl a • x} ≤ M n
    apply Submodule.span_le.mpr
    intro y hy
    change ∃ (a : U p) (x : X), x ∈ P n ∧ y = inc p.incl a • x at hy
    obtain ⟨a, x, hx, hxy⟩ := hy
    rw [hxy]
    let B : Basis ((I →₀ ℕ) × (K →₀ ℕ)) ℂ (U p) :=
      LieSubalgebra.relativePBWBasis (k.comap p.incl) hA bA bc
    let aX : U g →ₐ[ℂ] Module.End ℂ X := Algebra.lsmul ℂ ℂ X
    let L : U p →ₗ[ℂ] X := (aX.toLinearMap.flip x).comp (inc p.incl).toLinearMap
    have hLs (ab : (I →₀ ℕ) × (K →₀ ℕ)) : L (B ab) ∈ M n := by
      rcases ab with ⟨α, γ⟩
      let j := compactParabolicToCompact p k
      have hcomp (u : U (k.comap p.incl)) : inc p.incl (inc (k.comap p.incl).incl u) = inc k.incl (inc j u) := by
        change ((inc p.incl).comp (inc (k.comap p.incl).incl)) u = ((inc k.incl).comp (inc j)) u
        rw [← map_comp, ← map_comp]
        rfl
      let y := inc k.incl (inc j (bc.pbwBasis γ)) • x
      have hy := compactEnveloping_preserves_compactLieInducedFiltration k d
        n (inc j (bc.pbwBasis γ)) x hx
      have hBy : L (B (α, γ)) = inc p.incl (monP α) • y := by
        change inc p.incl (B (α, γ)) • x = _
        rw [LieSubalgebra.relativePBWBasis_apply, map_mul, hcomp, mul_smul]
      rw [hBy, ← E.symm_apply_apply y]
      apply mem_of_finsupp_components
        ((aX (inc p.incl (monP α))).comp E.symm.toLinearMap)
        (M n) (E y)
      rintro ⟨β, w⟩ hw
      let z := E.symm (Finsupp.single (β, w) (E y (β, w)))
      change inc p.incl (monP α) • z ∈ M n
      have hb : β.degree + w.degree ≤ n := (hdeg n y).mp hy _ hw
      by_cases hlt : w.degree < n
      · have hz : z ∈ M w.degree := by
          apply (hmem _ _).mpr
          intro ab hab
          rw [show E z = Finsupp.single (β, w) (E y (β, w)) from E.apply_symm_apply _] at hab
          have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hab)
          exact le_of_eq (congrArg (fun z : (I →₀ ℕ) × (J →₀ ℕ) ↦ z.2.degree) heq)
        have hz' : z ∈ F w.degree := (ih w.degree hlt).ge hz
        have hv := (ih w.degree hlt).le
          (parabolicInducedFiltration_stable p k d w.degree (monP α) hz')
        exact (hmem _ _).mpr (fun ab hab ↦ ((hmem _ _).mp hv ab hab).trans hlt.le)
      · have hβ : β = 0 := (Finsupp.degree_eq_zero_iff β).mp (by omega)
        have hw' : w.degree ≤ n := by omega
        subst β
        have hz : z = monW w • gen (E y (0, w)) := by
          rw [show z = E.symm (Finsupp.single (0, w) (E y (0, w))) from rfl, hs]
          simp [pbwMonomial_nil]
        rw [hz, ← mul_smul]
        apply (hmem _ _).mpr
        rw [he]
        intro ab hab
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hab)
        simpa only [heq] using hw'
    change L a ∈ M n
    have hspan : Submodule.span ℂ (Set.range B) ≤ (M n).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨ab, rfl⟩
      exact hLs ab
    have ha : a ∈ Submodule.span ℂ (Set.range B) := by
      rw [B.span_eq]
      exact Submodule.mem_top
    exact hspan ha

end Coordinates

section SuccessiveQuotients

variable {I J : Type u}
  (E : compactLieInducedModule k d ≃ₗ[ℂ] (((I →₀ ℕ) × (J →₀ ℕ)) →₀ V))

local notation "deg" => (fun ab : (I →₀ ℕ) × (J →₀ ℕ) ↦ ab.2.degree)

/-- The successive quotient is identified with the coordinates of exactly
the new transverse degree. -/
def parabolicInducedSuccessorEquiv
    (hF : ∀ n, F n = (finsuppDegreeBound (k := ℂ) (V := V) deg n).comap E.toLinearMap) (n : ℕ) :
    FiltrationSuccessor (parabolicInducedFiltration p k d) n ≃ₗ[ℂ]
      finsuppDegreePiece (k := ℂ) (V := V) deg (n + 1) := by
  have hm (m : ℕ) : (F m).map E.toLinearMap = finsuppDegreeBound (k := ℂ) (V := V) deg m := by
    rw [hF m, Submodule.map_comap_eq_of_surjective E.surjective]
  exact (filtrationSuccessorCongr E (parabolicInducedFiltration p k d)
    (finsuppDegreeBound (k := ℂ) deg) hm n).trans (finsuppDegreeQuotientEquiv (k := ℂ) deg n)

/-- The image of the ordinary filtration in the homogeneous transverse
coordinates consists of the single column with zero parabolic exponent. -/
theorem parabolicInducedCoefficient_image
    (hdeg : ∀ n x, x ∈ P n ↔ ∀ ab ∈ (E x).support, ab.1.degree + ab.2.degree ≤ n)
    (n : ℕ) :
    (P n).map ((finsuppDegreeProjection (k := ℂ) deg n).comp E.toLinearMap) =
      Finsupp.supported V ℂ {ab : (I →₀ ℕ) × (J →₀ ℕ) | ab.1 = 0 ∧ deg ab = n} := by
  classical
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply (Finsupp.mem_supported ℂ _).mpr
    intro ab hab
    change ab ∈ (finsuppDegreeProjection (k := ℂ) deg n (E x)).support at hab
    have hne := Finsupp.mem_support_iff.mp hab
    have hn : deg ab = n := by
      by_contra hn
      exact hne (by rw [finsuppDegreeProjection_apply, if_neg hn])
    have hx' : ab ∈ (E x).support := by
      rw [finsuppDegreeProjection_apply, if_pos hn] at hne
      exact Finsupp.mem_support_iff.mpr hne
    have hbound := (hdeg n x).mp hx ab hx'
    change ab.2.degree = n at hn
    exact ⟨(Finsupp.degree_eq_zero_iff ab.1).mp (by omega), hn⟩
  · intro hz
    have hcols := (Finsupp.mem_supported ℂ z).mp hz
    refine ⟨E.symm z, (hdeg n _).mpr ?_, ?_⟩
    · rw [E.apply_symm_apply]
      intro ab hab
      obtain ⟨ha, hb⟩ := hcols hab
      change ab.2.degree = n at hb
      simp only [ha, map_zero, zero_add, hb, le_refl]
    · change finsuppDegreeProjection (k := ℂ) deg n (E (E.symm z)) = z
      rw [E.apply_symm_apply]
      ext ab
      rw [finsuppDegreeProjection_apply]
      by_cases h : deg ab = n
      · rw [if_pos h]
      · rw [if_neg h]
        exact ((Finsupp.mem_supported' ℂ z).mp hz ab (fun hm ↦ h hm.2)).symm

end SuccessiveQuotients

end ClassicalFPP
