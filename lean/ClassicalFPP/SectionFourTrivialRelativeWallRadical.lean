import ClassicalFPP.SectionFourLemma47Normalization
import Mathlib.LinearAlgebra.Trace

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "I" => Fin n ⊕ Fin n
local notation "A" => @symplecticComplexification (Fin n) _ _
local notation "wt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "q" x:arg => lemma47OriginalSplitLeviProjection n x
local notation:max "N" x:arg => lemma47SplitRelativeData x
local notation:max "u" x:arg => LinearMap.range (N x).radicalEmbedding

/-- The radical of the normalized split parabolic is the subspace of
matrices strictly increasing the signed split weight. -/
theorem lemma47SplitRelativeRadical_mem_iff (x : Fin n → ℝ) (Y : g) :
    Y ∈ u x ↔ ∀ i j : I, wt x i ≤ wt x j → (A Y).val i j = 0 := by
  rw [(N x).radical_range]
  constructor
  · rintro ⟨Z, hZ, rfl⟩ i j hij
    change (q x) Z = 0 at hZ
    rcases hij.lt_or_eq with hlt | heq
    · exact Z.property (neg_lt_neg hlt)
    · have h := congrArg (fun V : l x ↦ (A V.val).val i j) hZ
      rwa [lemma47OriginalSplitLeviProjection_entry, if_pos heq, ZeroMemClass.coe_zero,
        map_zero, ZeroMemClass.coe_zero, Matrix.zero_apply] at h
  · intro h
    have hp : Y ∈ p x := fun i j hij ↦ h i j (le_of_lt (neg_lt_neg_iff.mp hij))
    refine ⟨⟨Y, hp⟩, ?_, rfl⟩
    change (q x) ⟨Y, hp⟩ = 0
    apply Subtype.ext
    apply (A).injective
    apply Subtype.ext
    ext i j
    change (A ((q x) ⟨Y, hp⟩).val).val i j = (A (0 : g)).val i j
    rw [lemma47OriginalSplitLeviProjection_entry, map_zero, ZeroMemClass.coe_zero, Matrix.zero_apply]
    split
    · exact h i j (le_of_eq ‹_›)
    · rfl

section Refinement

variable (x y : Fin n → ℝ)
  (hxy : ∀ i j : Fin n ⊕ Fin n, wt y i < wt y j → wt x i < wt x j)

include hxy in
theorem lemma47SplitParabolic_le_of_refinement : p x ≤ p y := by
  exact fun _ hY ↦ lemma47SplitParabolic_le_of_signed_order (S := ℂ) x y hxy hY

include hxy in
private theorem splitWeight_eq_of_refinement (i j : I) (h : wt x i = wt x j) :
    wt y i = wt y j :=
  (lt_trichotomy (wt y i) (wt y j)).elim (fun h' ↦ ((hxy i j h').ne h).elim)
    (fun h' ↦ h'.elim id (fun h' ↦ ((hxy j i h').ne h.symm).elim))

include hxy in
theorem lemma47SplitLevi_le_of_refinement : l x ≤ l y := by
  intro Y hY
  apply (mem_lemma47SplitLeviMatrixLie y (A Y)).mpr
  intro i j hij
  exact (mem_lemma47SplitLeviMatrixLie x (A Y)).mp hY i j
    (fun h ↦ hij (splitWeight_eq_of_refinement x y hxy i j h))

include hxy in
theorem lemma47SplitRelativeRadical_le_of_refinement : u y ≤ u x := by
  intro Y hY
  rw [lemma47SplitRelativeRadical_mem_iff] at hY ⊢
  intro i j hij
  apply hY
  exact le_of_not_gt (fun h ↦ (not_lt_of_ge hij) (hxy j i h))

include hxy in
/-- The coarser Levi projection restricts to the relative parabolic in
the coarser Levi and preserves the original fine Levi projection. -/
theorem lemma47SplitLeviProjection_preserves_fine_flag (Y : p x) :
    let Z := (q y) ⟨Y.val, lemma47SplitParabolic_le_of_refinement x y hxy Y.property⟩
    ∃ hZ : Z.val ∈ p x, (q x) ⟨Z.val, hZ⟩ = (q x) Y := by
  obtain ⟨a, rfl, _, hproj⟩ := lemma47OriginalSplitLeviProjection_stages n x y hxy
  exact hproj Y

private theorem splitRadical_disjoint_levi (y : Fin n → ℝ) :
    Disjoint (u y) (l y).toSubmodule := by
  apply Submodule.disjoint_def.mpr
  intro Y hu hl
  rw [lemma47SplitRelativeRadical_mem_iff] at hu
  have hl := (mem_lemma47SplitLeviMatrixLie y (A Y)).mp (show A Y ∈ lemma47SplitLeviMatrixLie y from hl)
  apply (A).injective
  apply Subtype.ext
  ext i j
  rw [map_zero, ZeroMemClass.coe_zero, Matrix.zero_apply]
  by_cases hij : wt y i = wt y j
  · exact hu i j (le_of_eq hij)
  · exact hl i j hij

include hxy in
/-- The fine radical is the direct sum of the coarser radical and the
relative radical lying in its Levi. The two summands are the actual
subspaces of the original complexified Lie algebra. -/
theorem lemma47SplitRelativeRadical_decomposition :
    u x = u y ⊔ ((u x) ⊓ (l y).toSubmodule) ∧
      Disjoint (u y) ((u x) ⊓ (l y).toSubmodule) := by
  refine ⟨le_antisymm ?_ (sup_le (lemma47SplitRelativeRadical_le_of_refinement x y hxy) inf_le_left),
    (splitRadical_disjoint_levi y).mono_right inf_le_right⟩
  intro Y hY
  obtain ⟨Y₀, hY₀, rfl⟩ := (N x).radical_range ▸ hY
  change (q x) Y₀ = 0 at hY₀
  let Y₁ : p y := ⟨Y₀.val, lemma47SplitParabolic_le_of_refinement x y hxy Y₀.property⟩
  let Z := (q y) Y₁
  obtain ⟨hZ, hqZ⟩ := lemma47SplitLeviProjection_preserves_fine_flag x y hxy Y₀
  have hZrad : Z.val ∈ u x := by
    rw [(N x).radical_range]
    exact ⟨⟨Z.val, hZ⟩, hqZ.trans hY₀, rfl⟩
  have hYrad : Y₀.val - Z.val ∈ u y := by
    rw [(N y).radical_range]
    let Z₁ := LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n y) Z
    refine ⟨Y₁ - Z₁, ?_, rfl⟩
    change (q y) (Y₁ - Z₁) = 0
    rw [map_sub, lemma47OriginalSplitLeviProjection_retraction, sub_self]
  exact Submodule.mem_sup.mpr ⟨Y₀.val - Z.val, hYrad, Z.val, ⟨hZrad, Z.property⟩,
    sub_add_cancel _ _⟩

end Refinement

/-- The radical is stable under the adjoint action of the split
parabolic, with its action inherited from the inducing data. -/
private theorem splitRadical_lie_mem (x : Fin n → ℝ) (X : p x) {Y : g} (hY : Y ∈ u x) :
    ⁅X.val, Y⁆ ∈ u x := by
  obtain ⟨v, rfl⟩ := hY
  exact ⟨(N x).radical.action X v, (N x).radical_action X v⟩

private def splitRadicalAdjoint (x : Fin n → ℝ) (X : p x) : Module.End ℂ (u x) :=
  (LieAlgebra.ad ℂ g X.val).restrict fun _ h ↦ splitRadical_lie_mem x X h

universe v

private theorem halfDensity_eq_trace_range
    {A₁ B₁ 𝔞 𝔩 : Type v} [CommRing A₁] [HopfAlgebra ℂ A₁] [CommRing B₁] [HopfAlgebra ℂ B₁]
    [LieRing 𝔞] [LieAlgebra ℂ 𝔞] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    {P₁ : GKCoordinates A₁ 𝔞} [P₁.Presentation] {L₁ : GKCoordinates B₁ 𝔩} [L₁.Presentation]
    (D : OrdinaryInduction.NormalizedData P₁ L₁) (X : D.parabolicData.parabolic)
    (f : Module.End ℂ (LinearMap.range D.parabolicData.radicalEmbedding))
    (hf : ∀ z, (f z).val = ⁅X.val, z.val⁆) :
    D.halfDensity.differential X =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (LinearMap.range D.parabolicData.radicalEmbedding) f := by
  let R := D.parabolicData
  let E := LinearEquiv.ofInjective R.radicalEmbedding R.radical_injective
  have h : E.conj (R.radical.action X) = f := by
    apply LinearMap.ext
    intro z
    have hz : R.radicalEmbedding (E.symm z) = z.val :=
      congrArg Subtype.val (E.apply_symm_apply z)
    apply Subtype.ext
    change R.radicalEmbedding (R.radical.action X (E.symm z)) = (f z).val
    rw [R.radical_action, hz, hf]
  rw [D.halfTrace, ← h, LinearMap.trace_conj']

/-- The half-density differential is one half the adjoint trace on
the actual radical subspace in the original Lie algebra. -/
theorem lemma47Split_halfDensity_eq_originalRadicalTrace (x : Fin n → ℝ) (X : p x) :
    (lemma47SplitNormalizedData x).halfDensity.differential X =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (u x) (splitRadicalAdjoint x X) :=
  halfDensity_eq_trace_range (lemma47SplitNormalizedData x) X (splitRadicalAdjoint x X) (fun _ ↦ rfl)

private abbrev splitRelativeRadical (x y : Fin n → ℝ) : Submodule ℂ g :=
  (u x) ⊓ (l y).toSubmodule

private abbrev splitRelativeParabolic (x y : Fin n → ℝ) : LieSubalgebra ℂ g :=
  (p x) ⊓ (l y)

section RelativeTrace

variable (x y : Fin n → ℝ)
  (hxy : ∀ i j : Fin n ⊕ Fin n, wt y i < wt y j → wt x i < wt x j)

local notation "W" => splitRelativeRadical x y
local notation "Q" => splitRelativeParabolic x y

/-- The infinitesimal action on the radical of the relative parabolic
inside the coarser Levi. -/
def lemma47SplitRelativeRadicalAdjoint (X : Q) : Module.End ℂ W :=
  (LieAlgebra.ad ℂ g X.val).restrict fun _ h ↦
    ⟨splitRadical_lie_mem x ⟨X.val, X.property.1⟩ h.1, (l y).lie_mem X.property.2 h.2⟩

private theorem trace_eq_add_of_disjoint_sup
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R U W₀ : Submodule ℂ V) (hsum : R = U ⊔ W₀) (hdis : Disjoint U W₀)
    (f : Module.End ℂ V) (a : Module.End ℂ R) (b : Module.End ℂ U) (c : Module.End ℂ W₀)
    (ha : ∀ z, (a z).val = f z.val) (hb : ∀ z, (b z).val = f z.val)
    (hc : ∀ z, (c z).val = f z.val) :
    LinearMap.trace ℂ R a = LinearMap.trace ℂ U b + LinearMap.trace ℂ W₀ c := by
  let add : (U × W₀) →ₗ[ℂ] R :=
    (U.subtype.coprod W₀.subtype).codRestrict R (fun z ↦ by
      change z.1.val + z.2.val ∈ R
      rw [hsum]
      exact Submodule.mem_sup.mpr ⟨_, z.1.property, _, z.2.property, rfl⟩)
  have hbij : Function.Bijective add := by
    refine ⟨(injective_iff_map_eq_zero add).mpr ?_, ?_⟩
    · intro v hv
      have hz : v.1.val + v.2.val = 0 := congrArg Subtype.val hv
      have he : v.1.val = -v.2.val := eq_neg_of_add_eq_zero_left hz
      have h₁ : v.1.val = 0 := Submodule.disjoint_def.mp hdis
        v.1.val v.1.property (he.symm ▸ W₀.neg_mem v.2.property)
      have h₂ : v.2.val = 0 := by rwa [h₁, zero_add] at hz
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    · intro v
      have hv : v.val ∈ U ⊔ W₀ :=
        (congrArg (fun S : Submodule ℂ V ↦ v.val ∈ S) hsum).mp v.property
      obtain ⟨u₀, hu₀, w₀, hw₀, h⟩ := Submodule.mem_sup.mp hv
      exact ⟨(⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩), Subtype.ext h⟩
  let E := LinearEquiv.ofBijective add hbij
  have hE (u₀ : U) (w₀ : W₀) : (E (u₀, w₀)).val = u₀.val + w₀.val := rfl
  have h : E.conj (b.prodMap c) = a := by
    apply LinearMap.ext
    intro z
    obtain ⟨⟨u₀, w₀⟩, rfl⟩ := E.surjective z
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    apply Subtype.ext
    change (E (b u₀, c w₀)).val = (a (E (u₀, w₀))).val
    rw [hE, ha, hE, hb, hc, map_add]
  rw [← h, LinearMap.trace_conj', LinearMap.trace_prodMap']

set_option maxHeartbeats 650000 in
include hxy in
/-- On the relative parabolic the original half-density is the sum of
the outer half-density and the adjoint half-trace on the relative
radical. This equality uses the original Lie actions and projections. -/
theorem lemma47Split_halfDensity_add_relative (X : Q) :
    (lemma47SplitNormalizedData x).halfDensity.differential (⟨X.val, X.property.1⟩ : p x) =
      (lemma47SplitNormalizedData y).halfDensity.differential
        (⟨X.val, lemma47OriginalSplitLevi_le_parabolic n y X.property.2⟩ : p y) +
      (1 / 2 : ℂ) * LinearMap.trace ℂ W (lemma47SplitRelativeRadicalAdjoint x y X) := by
  let X₁ : p x := ⟨X.val, X.property.1⟩
  let X₂ : p y := ⟨X.val, lemma47OriginalSplitLevi_le_parabolic n y X.property.2⟩
  let a := splitRadicalAdjoint x X₁
  let b := splitRadicalAdjoint y X₂
  let c := lemma47SplitRelativeRadicalAdjoint x y X
  obtain ⟨hsum, hdis⟩ := lemma47SplitRelativeRadical_decomposition x y hxy
  have ht : LinearMap.trace ℂ (u x) a = LinearMap.trace ℂ (u y) b + LinearMap.trace ℂ W c := by
    exact trace_eq_add_of_disjoint_sup (u x) (u y) (W) hsum hdis (LieAlgebra.ad ℂ g X.val)
      a b c (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hx : (lemma47SplitNormalizedData x).halfDensity.differential X₁ =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (u x) a :=
    lemma47Split_halfDensity_eq_originalRadicalTrace x X₁
  have hy : (lemma47SplitNormalizedData y).halfDensity.differential X₂ =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (u y) b :=
    lemma47Split_halfDensity_eq_originalRadicalTrace y X₂
  have add_half_traces {h₁ h₂ a₀ b₀ c₀ : ℂ} (h₁a : h₁ = (1 / 2 : ℂ) * a₀)
      (h₂b : h₂ = (1 / 2 : ℂ) * b₀) (habc : a₀ = b₀ + c₀) :
      h₁ = h₂ + (1 / 2 : ℂ) * c₀ := by
    rw [h₁a, h₂b, habc, mul_add]
  exact add_half_traces hx hy ht

end RelativeTrace

end ClassicalFPP.SectionFour
