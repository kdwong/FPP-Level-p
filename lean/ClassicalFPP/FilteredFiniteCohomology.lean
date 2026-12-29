import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic

noncomputable section

namespace ClassicalFPP

variable {k U V W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private theorem finite_range_of_finite_comparison {E H T : Type*}
    [AddCommGroup E] [Module k E] [AddCommGroup H] [Module k H]
    [AddCommGroup T] [Module k T] (f : E →ₗ[k] H) (q : E →ₗ[k] T)
    (S : Submodule k H) [Module.Finite k S] [Module.Finite k q.range]
    (h : ∀ x, q x = 0 → f x ∈ S) : Module.Finite k f.range := by
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr q.surjective_rangeRestrict)
  let L := (f.comp s).range
  letI : Module.Finite k L :=
    Module.Finite.of_surjective (f.comp s).rangeRestrict (f.comp s).surjective_rangeRestrict
  have hle : f.range ≤ S ⊔ L := by
    rintro _ ⟨x, rfl⟩
    let y := s (q.rangeRestrict x)
    have hqy : q y = q x := congrArg Subtype.val (LinearMap.congr_fun hs (q.rangeRestrict x))
    have hz : q (x - y) = 0 := by rw [map_sub, hqy, sub_self]
    refine Submodule.mem_sup.mpr ⟨f (x - y), h _ hz, f y, ⟨q.rangeRestrict x, rfl⟩, ?_⟩
    rw [← map_add, sub_add_cancel]
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

variable (b : U →ₗ[k] V) (d : V →ₗ[k] W)

/-- Cocycles modulo the coboundaries, expressed as a quotient of the
linear kernel. In degree zero the preceding map is taken to be zero. -/
abbrev linearCohomology := d.ker ⧸ b.range.comap d.ker.subtype

section Congruence

variable {U' V' W' : Type*} [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- Termwise equivalences commuting with the differentials identify the
actual quotients of cocycles by coboundaries. -/
def linearCohomologyCongr (b' : U' →ₗ[k] V') (d' : V' →ₗ[k] W')
    (a : U ≃ₗ[k] U') (c : V ≃ₗ[k] V') (e : W ≃ₗ[k] W')
    (hb : ∀ x, c (b x) = b' (a x)) (hd : ∀ x, e (d x) = d' (c x)) :
    linearCohomology b d ≃ₗ[k] linearCohomology b' d' := by
  let f : d.ker →ₗ[k] d'.ker :=
    (c.toLinearMap.comp d.ker.subtype).codRestrict _ fun x ↦ by
      change d' (c x.val) = 0
      rw [← hd, show d x.val = 0 from x.property, map_zero]
  have hfs : Function.Surjective f := by
    intro y
    have h₁ : e (d (c.symm y.val)) = 0 := by
      rw [hd, c.apply_symm_apply]
      exact y.property
    exact ⟨⟨c.symm y.val, e.injective (h₁.trans e.map_zero.symm)⟩,
      Subtype.ext (c.apply_symm_apply y.val)⟩
  let F := LinearEquiv.ofBijective f
    ⟨fun x y h ↦ Subtype.ext (c.injective (congrArg Subtype.val h)), hfs⟩
  let q := (b'.range.comap d'.ker.subtype).mkQ.comp F.toLinearMap
  have hq : Function.Surjective q :=
    (b'.range.comap d'.ker.subtype).mkQ_surjective.comp F.surjective
  have hk : (b.range.comap d.ker.subtype) = q.ker := by
    ext x
    change (∃ t, b t = x.val) ↔
      (Submodule.Quotient.mk (F x) : linearCohomology b' d') = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change (∃ t, b t = x.val) ↔ ∃ t', b' t' = c x.val
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨a t, (hb t).symm.trans (congrArg c ht)⟩
    · rintro ⟨t, ht⟩
      refine ⟨a.symm t, c.injective ?_⟩
      simpa only [hb, a.apply_symm_apply] using ht
  exact (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)

end Congruence

section Filtration

variable {T : ℕ → Type*} [∀ p, AddCommGroup (T p)] [∀ p, Module k (T p)]
  (F : ℕ → Submodule k V) (G : ℕ → Submodule k W)

/-- The cochains in filtration degree `p` whose differentials vanish in
the corresponding graded quotient. -/
abbrev gradedCycles (p : ℕ) : Submodule k V := F p ⊓ (G (p + 1)).comap d

/-- A bounded filtration gives finite-dimensional cohomology if each
space of graded cocycles has a finite-dimensional comparison whose
kernel consists of coboundaries modulo the next filtration term. -/
theorem finite_linearCohomology_of_gradedComparisons
    (hdb : d.comp b = 0) (r : ℕ) (hF₀ : F 0 = ⊤) (hFr : F r = ⊥)
    (q : ∀ p, gradedCycles d F G p →ₗ[k] T p)
    (hfin : ∀ p < r, Module.Finite k (q p).range)
    (hker : ∀ p < r, ∀ z : gradedCycles d F G p, q p z = 0 →
      ∃ u, z.val - b u ∈ F (p + 1)) :
    Module.Finite k (linearCohomology b d) := by
  let B := b.range.comap d.ker.subtype
  let Z (p : ℕ) := (F p).comap d.ker.subtype
  let π (p : ℕ) : Z p →ₗ[k] linearCohomology b d := B.mkQ.comp (Z p).subtype
  let G' (p : ℕ) := (π p).range
  have hzero : G' r = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨z, rfl⟩
    have hz : ((z.val : d.ker) : V) ∈ F r := z.property
    rw [hFr, Submodule.mem_bot] at hz
    have hz' : z = 0 := Subtype.ext (Subtype.ext hz)
    rw [hz', map_zero]
    exact Submodule.zero_mem _
  have hstep (p : ℕ) (hp : p < r) (hnext : Module.Finite k (G' (p + 1))) :
      Module.Finite k (G' p) := by
    letI := hnext
    let i : Z p →ₗ[k] gradedCycles d F G p :=
      (d.ker.subtype.comp (Z p).subtype).codRestrict _ (fun z ↦
        ⟨z.property, by
          change d z.val.val ∈ G (p + 1)
          rw [show d z.val.val = 0 from z.val.property]
          exact Submodule.zero_mem _⟩)
    let f := (q p).comp i
    letI := hfin p hp
    letI : Module.Finite k f.range := by
      have hle : f.range ≤ (q p).range := LinearMap.range_comp_le_range _ _
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    apply finite_range_of_finite_comparison (π p) f (G' (p + 1))
    intro z hz
    obtain ⟨u, hu⟩ := hker p hp (i z) hz
    have hbu : d (b u) = 0 := LinearMap.congr_fun hdb u
    let v : d.ker := ⟨b u, hbu⟩
    have hv : v ∈ B := LinearMap.mem_range_self b u
    have hw : z.val - v ∈ Z (p + 1) := hu
    have hπ : B.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hv
    refine ⟨⟨z.val - v, hw⟩, ?_⟩
    change B.mkQ (z.val - v) = B.mkQ z.val
    rw [map_sub, hπ, sub_zero]
  have hfinite : ∀ j ≤ r, Module.Finite k (G' (r - j)) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [Nat.sub_zero, hzero]
        infer_instance
    | succ j ih =>
        intro hj
        apply hstep _ (by omega)
        rw [show r - (j + 1) + 1 = r - j by omega]
        exact ih (by omega)
  letI : Module.Finite k (G' 0) := by
    exact Eq.mp (congrArg (fun j : ℕ ↦ Module.Finite k (G' j)) (Nat.sub_self r))
      (hfinite r le_rfl)
  let L : G' 0 →ₗ[k] linearCohomology b d := (G' 0).subtype
  apply Module.Finite.of_surjective L
  intro x
  obtain ⟨z, rfl⟩ := B.mkQ_surjective x
  have hz : z ∈ Z 0 := by
    change z.val ∈ F 0
    rw [hF₀]
    exact Submodule.mem_top
  exact ⟨⟨B.mkQ z, ⟨⟨z, hz⟩, rfl⟩⟩, rfl⟩

end Filtration

section Thresholds

variable {T : ℝ → Type*} [∀ s, AddCommGroup (T s)] [∀ s, Module k (T s)]
  (levels : Finset ℝ) (F : Finset ℝ → Submodule k V)

/-- The space of cocycles in a specified part of a finite filtration. -/
abbrev thresholdCycles (j : Finset ℝ) : Submodule k d.ker :=
  (F j).comap d.ker.subtype

/-- A cochain complex has finite-dimensional cohomology if, at each
real threshold, the weakly filtered cocycles have a finite-dimensional
comparison whose kernel can be moved into the strict filtration by
subtracting a coboundary. -/
theorem finite_linearCohomology_of_finiteThresholdComparisons
    (hdb : d.comp b = 0) (hF : F levels = ⊤) (h₀ : F ∅ = ⊥)
    (q : ∀ s : ℝ, thresholdCycles d F (levels.filter (s ≤ ·)) →ₗ[k] T s)
    (hfin : ∀ s ∈ levels, Module.Finite k (q s).range)
    (hker : ∀ s ∈ levels, ∀ z : thresholdCycles d F (levels.filter (s ≤ ·)),
      q s z = 0 → ∃ u, z.val.val - b u ∈ F (levels.filter (s < ·))) :
    Module.Finite k (linearCohomology b d) := by
  classical
  let B := b.range.comap d.ker.subtype
  let Z := thresholdCycles d F
  let π (j : Finset ℝ) : Z j →ₗ[k] linearCohomology b d := B.mkQ.comp (Z j).subtype
  let R (j : Finset ℝ) := (π j).range
  have hzero : R ∅ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨z, rfl⟩
    have hz : z.val.val ∈ F ∅ := z.property
    rw [h₀, Submodule.mem_bot] at hz
    rw [show z = 0 from Subtype.ext (Subtype.ext hz), map_zero]
    exact Submodule.zero_mem _
  have hstep (s : ℝ) (hs : s ∈ levels)
      (hnext : Module.Finite k (R (levels.filter (s < ·)))) :
      Module.Finite k (R (levels.filter (s ≤ ·))) := by
    letI := hnext
    letI := hfin s hs
    apply finite_range_of_finite_comparison (π (levels.filter (s ≤ ·)))
      (q s) (R (levels.filter (s < ·)))
    intro z hz
    obtain ⟨u, hu⟩ := hker s hs z hz
    let v : d.ker := ⟨b u, LinearMap.congr_fun hdb u⟩
    have hv : v ∈ B := LinearMap.mem_range_self b u
    have hw : z.val - v ∈ Z (levels.filter (s < ·)) := hu
    have hp : B.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hv
    refine ⟨⟨z.val - v, hw⟩, ?_⟩
    change B.mkQ (z.val - v) = B.mkQ z.val
    rw [map_sub, hp, sub_zero]
  have aux (j : Finset ℝ)
      (hj : j = levels ∨ ∃ s : ℝ, j = levels.filter (s < ·)) :
      Module.Finite k (R j) := by
    induction h : j.card using Nat.strong_induction_on generalizing j with
    | h m ih =>
        by_cases hne : j.Nonempty
        · let s := j.min' hne
          have hs : s ∈ j := Finset.min'_mem j hne
          have hs' : s ∈ levels := by
            rcases hj with rfl | ⟨t, ht⟩
            · exact hs
            · exact (Finset.mem_filter.mp (ht ▸ hs)).1
          have he : j = levels.filter (s ≤ ·) := by
            ext t
            constructor
            · intro ht
              refine Finset.mem_filter.mpr ⟨?_, Finset.min'_le j t ht⟩
              rcases hj with rfl | ⟨a, ha⟩
              · exact ht
              · exact (Finset.mem_filter.mp (ha ▸ ht)).1
            · rintro ht
              obtain ⟨ht', hst⟩ := Finset.mem_filter.mp ht
              rcases hj with rfl | ⟨a, ha⟩
              · exact ht'
              · rw [ha]
                exact Finset.mem_filter.mpr
                  ⟨ht', ((Finset.mem_filter.mp (ha ▸ hs)).2).trans_le hst⟩
          have hlt : (levels.filter (s < ·)).card < m := by
            rw [← h, he]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro t ht
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
                (Finset.mem_filter.mp ht).2.le⟩
            · intro hEq
              have hm : s ∈ levels.filter (s ≤ ·) := Finset.mem_filter.mpr ⟨hs', le_rfl⟩
              exact (lt_irrefl s) (Finset.mem_filter.mp (hEq.symm ▸ hm)).2
          exact he.symm ▸ hstep s hs'
            (ih _ hlt _ (Or.inr ⟨s, rfl⟩) rfl)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, hzero]
          infer_instance
  letI : Module.Finite k (R levels) := aux levels (Or.inl rfl)
  apply Module.Finite.of_surjective (R levels).subtype
  intro x
  obtain ⟨z, rfl⟩ := B.mkQ_surjective x
  have hz : z ∈ Z levels := by
    change z.val ∈ F levels
    rw [hF]
    exact Submodule.mem_top
  exact ⟨⟨B.mkQ z, ⟨⟨z, hz⟩, rfl⟩⟩, rfl⟩

end Thresholds

end ClassicalFPP
