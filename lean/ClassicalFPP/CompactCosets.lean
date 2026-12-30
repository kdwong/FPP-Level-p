import SharedGK.Modules.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-! Separation of compact families of real points. -/
noncomputable section
namespace ClassicalFPP.CompactFactor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

variable {A L : Type} [CommRing A] [Algebra ℝ A] [TopologicalSpace L] [CompactSpace L]

/-- Disjoint compact families of real points can be separated uniformly
by one element of the real coordinate algebra. -/
theorem separate_compact_families (p q : L → A →ₐ[ℝ] ℝ)
    (hp : ∀ a, Continuous fun x ↦ p x a)
    (hq : ∀ a, Continuous fun x ↦ q x a)
    (hd : ∀ x y, p x ≠ q y) :
    ∃ a : A, (∀ x, p x a ≤ 1/4) ∧ (∀ y, 3/4 ≤ q y a) := by
  let e : (A →ₐ[ℝ] ℝ) → (A → ℝ) := fun f a ↦ f a
  letI : TopologicalSpace (A →ₐ[ℝ] ℝ) := TopologicalSpace.induced e inferInstance
  have he : Topology.IsEmbedding e :=
    ⟨⟨rfl⟩,fun _ _ h ↦ AlgHom.ext (congrFun h)⟩
  letI : T2Space (A →ₐ[ℝ] ℝ) := he.t2Space
  have h₁ : IsCompact (Set.range p) :=
    isCompact_range (continuous_induced_rng.mpr (continuous_pi hp))
  have h₂ : IsCompact (Set.range q) :=
    isCompact_range (continuous_induced_rng.mpr (continuous_pi hq))
  let S := Set.range p ∪ Set.range q
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (h₁.union h₂)
  let r : A →ₐ[ℝ] C(S, ℝ) :=
    { toFun := fun a ↦
        ⟨fun x ↦ x.val a,(continuous_apply a).comp (he.continuous.comp continuous_subtype_val)⟩
      map_one' := ContinuousMap.ext fun x ↦ map_one x.val
      map_mul' := fun a b ↦ ContinuousMap.ext fun x ↦ map_mul x.val a b
      map_zero' := ContinuousMap.ext fun x ↦ map_zero x.val
      map_add' := fun a b ↦ ContinuousMap.ext fun x ↦ map_add x.val a b
      commutes' := fun a ↦ ContinuousMap.ext fun x ↦ x.val.commutes a }
  have hs : r.range.SeparatesPoints := by
    intro x y hxy
    by_contra! h
    apply hxy
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    exact h (r a) ⟨r a,⟨a,rfl⟩,rfl⟩
  have d : Disjoint (Set.range p) (Set.range q) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact hd x y hy.symm
  obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed
    (h₁.isClosed.preimage (continuous_subtype_val (p := fun x ↦ x ∈ S)))
    (h₂.isClosed.preimage continuous_subtype_val) (d.preimage Subtype.val)
  obtain ⟨b,hb⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    r.range hs f f.continuous (1/4) (by norm_num)
  obtain ⟨a,ha⟩ := b.property
  have ht (x : S) : |x.val a - f x| < 1/4 := by
    have hx : ‖b.val x - f x‖ < 1/4 := hb x
    rw [← ha,Real.norm_eq_abs] at hx
    exact hx
  refine ⟨a,fun x ↦ ?_,fun y ↦ ?_⟩
  · let t : S := ⟨p x,Or.inl ⟨x,rfl⟩⟩
    have h : f t = 0 := hf (show t.val ∈ Set.range p from ⟨x,rfl⟩)
    have hu := (abs_lt.mp (ht t)).2
    rw [h,sub_zero] at hu
    exact hu.le
  · let t : S := ⟨q y,Or.inr ⟨y,rfl⟩⟩
    have h : f t = 1 := hg (show t.val ∈ Set.range q from ⟨y,rfl⟩)
    have hl := (abs_lt.mp (ht t)).1
    rw [h] at hl
    change 3/4 ≤ t.val a
    linarith

end ClassicalFPP.CompactFactor
