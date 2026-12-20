import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactMultiplicity
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! Finite compact multiplicities of the two-string orthogonal sum. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Matrix.Norms.Operator Manifold ContDiff DirectSum MonoidAlgebra

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

private instance (k : ℕ) : AddCommGroup (planeDiscreteCompactCarrier k) := by
  letI : ∀ n : ℕ, AddCommGroup (planeDiscreteExtremeSpan (k + 2 * n)) :=
    fun _ => inferInstance
  infer_instance

/-- Projection of an intertwiner into one constituent of the algebraic
orthogonal-plane sum. -/
def planeDiscreteCompactSum_component
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    (k m : ℕ)
    (f : τ.IntertwiningMap (planeDiscreteCompactSum k)) :
    τ.IntertwiningMap (planeDiscreteExtremeCompactType (k + 2 * m)) :=
  ⟨(DirectSum.component ℂ ℕ
      (fun n : ℕ => ↥(planeDiscreteExtremeSpan (k + 2 * n))) m).comp f.toLinearMap,
    fun a => by
      apply LinearMap.ext
      intro v
      have h := congrArg
        (fun w : planeDiscreteCompactCarrier k =>
          (DirectSum.component ℂ ℕ
            (fun n : ℕ => ↥(planeDiscreteExtremeSpan (k + 2 * n))) m) w)
        (IntertwiningMap.isIntertwining
          (ρ := τ) (σ := planeDiscreteCompactSum k) f a v)
      change (f ((τ a) v)) m =
        ((DirectSum.lmap (fun n : ℕ =>
          planeDiscreteExtremeCompactType (k + 2 * n) a)) (f v)) m at h
      rw [DirectSum.lmap_apply] at h
      exact h⟩

/-- An intertwiner from an irreducible representation vanishes if it
annihilates one nonzero vector. -/
theorem planeDiscrete_intertwiner_eq_zero_of_apply_eq_zero
    {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommMonoid W] [Module ℂ W]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    [Representation.IsIrreducible τ]
    (σ : Representation ℂ planeOriginalPlaneCompact W)
    (f : τ.IntertwiningMap σ) (v : U) (hv : v ≠ 0)
    (hfv : f v = 0) : f = 0 := by
  rcases eq_bot_or_eq_top f.ker with hbot | htop
  · have hmem : v ∈ f.ker := hfv
    rw [hbot] at hmem
    exact False.elim (hv ((Submodule.mem_bot ℂ).mp hmem))
  · apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    have hw : w ∈ f.ker := by rw [htop]; exact Submodule.mem_top
    exact hw

/-- Two intertwiners from an irreducible representation are equal if they
agree on one nonzero vector. -/
theorem planeDiscrete_intertwiner_eq_of_apply_eq
    {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommMonoid W] [Module ℂ W]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    [Representation.IsIrreducible τ]
    (σ : Representation ℂ planeOriginalPlaneCompact W)
    (f g : τ.IntertwiningMap σ) (v : U) (hv : v ≠ 0)
    (hfg : f v = g v) : f = g := by
  let S : Subrepresentation τ :=
    ⟨LinearMap.eqLocus f.toLinearMap g.toLinearMap,
      fun a w hw => by
        change f w = g w at hw
        change f (τ a w) = g (τ a w)
        rw [IntertwiningMap.isIntertwining
              (ρ := τ) (σ := σ) f a w,
            IntertwiningMap.isIntertwining
              (ρ := τ) (σ := σ) g a w, hw]⟩
  have hSne : S ≠ ⊥ := by
    intro hbot
    have hvS : v ∈ S := hfg
    rw [hbot] at hvS
    exact hv ((Submodule.mem_bot ℂ).mp hvS)
  have hStop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hSne
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  have hw : w ∈ S := by rw [hStop]; exact Submodule.mem_top
  exact hw

private theorem planeDiscrete_irreducible_exists_ne_zero
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    [Representation.IsIrreducible τ] :
    ∃ v : U, v ≠ 0 := by
  letI : IsSimpleModule ℂ[planeOriginalPlaneCompact] τ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
  letI : Nontrivial U := IsSimpleModule.nontrivial ℂ[planeOriginalPlaneCompact] τ.asModule
  exact exists_ne (0 : U)

/-- Every irreducible finite-dimensional compact representation has a
finite-dimensional intertwining space into the algebraic two-string sum. -/
theorem planeDiscreteCompactSum_finite_multiplicity
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ planeOriginalPlaneCompact U)
    [Representation.IsIrreducible τ]
    (k : ℕ) (hk : 0 < k) :
    Module.Finite ℂ (τ.IntertwiningMap (planeDiscreteCompactSum k)) := by
  classical
  obtain ⟨v₀, hv₀⟩ := planeDiscrete_irreducible_exists_ne_zero τ
  let ρ (m : ℕ) := planeDiscreteExtremeCompactType (k + 2 * m)
  let comp (m : ℕ) (f : τ.IntertwiningMap (planeDiscreteCompactSum k)) :
      τ.IntertwiningMap (ρ m) := planeDiscreteCompactSum_component τ k m f
  obtain ⟨n, hzero⟩ :
      ∃ n : ℕ, ∀ m : ℕ, m ≠ n → ∀ g : τ.IntertwiningMap (ρ m), g = 0 := by
    by_cases h : ∃ n : ℕ, ∃ g : τ.IntertwiningMap (ρ n), g ≠ 0
    · obtain ⟨n, g, hg⟩ := h
      refine ⟨n, fun m hm f => ?_⟩
      exact (planeDiscreteCompactSum_at_most_one_constituent τ k hk n m hm.symm g f).resolve_left hg
    · refine ⟨0, fun m _ g => ?_⟩
      by_contra hg
      exact h ⟨m, g, hg⟩
  let b := planeDiscreteExtremeBasis (k + 2 * n) (by omega)
  let F : (τ.IntertwiningMap (planeDiscreteCompactSum k)) →ₗ[ℂ]
      (Fin 2 → ℂ) := {
    toFun := fun f i => b.repr ((comp n f) v₀) i
    map_add' := by
      intro f g
      funext i
      simp [comp, planeDiscreteCompactSum_component]
    map_smul' := by
      intro c f
      funext i
      simp [comp, planeDiscreteCompactSum_component] }
  have hF : Function.Injective F := by
    intro f g hfg
    have hval : (comp n f) v₀ = (comp n g) v₀ := by
      apply b.repr.injective
      ext i
      exact congrFun hfg i
    have hcomp : comp n f = comp n g := by
      exact planeDiscrete_intertwiner_eq_of_apply_eq
        τ (ρ n) (comp n f) (comp n g) v₀ hv₀ hval
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply DFinsupp.ext
    intro m
    by_cases hm : m = n
    · subst m
      have h := congrArg (fun q : τ.IntertwiningMap (ρ n) => q v) hcomp
      exact h
    · have hf0 := hzero m hm (comp m f)
      have hg0 := hzero m hm (comp m g)
      have hfv : f v m = 0 := by
        have h := congrArg (fun q : τ.IntertwiningMap (ρ m) => q v) hf0
        change (f v) m = 0 at h
        exact h
      have hgv : g v m = 0 := by
        have h := congrArg (fun q : τ.IntertwiningMap (ρ m) => q v) hg0
        change (g v) m = 0 at h
        exact h
      exact hfv.trans hgv.symm
  exact Module.Finite.of_injective F hF

/-- The actual orthogonal-plane action on the algebraic two-string sum is
admissible. -/
theorem planeDiscreteCompactSum_admissible (k : ℕ) (hk : 0 < k) :
    @IsAdmissible
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact (planeDiscreteCompactCarrier k)
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance
      (planeDiscreteCompactSum k) := by
  letI : ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
    planeOriginalPlaneCompactChart
  intro τ hτsmooth hτirr
  letI : Representation.IsIrreducible τ.ρ := hτirr
  exact planeDiscreteCompactSum_finite_multiplicity τ.ρ k hk

/-- The algebraic two-string representation and its orthogonal-plane
direct-sum realization are equivalent. -/
def planeDiscreteCompactAction_equiv_sum (k : ℕ) (hk : 0 < k) :
    (planeDiscreteCompactAction k hk).Equiv (planeDiscreteCompactSum k) :=
  Representation.Equiv.mk (planeDiscreteCarrierEquiv k hk) (by
    intro g
    apply LinearMap.ext
    intro v
    change (planeDiscreteCarrierEquiv k hk)
        ((planeDiscreteCarrierEquiv k hk).symm
          (planeDiscreteCompactSum k g ((planeDiscreteCarrierEquiv k hk) v))) =
            planeDiscreteCompactSum k g ((planeDiscreteCarrierEquiv k hk) v)
    simp)

/-- The transported orthogonal-plane action on the two-string carrier is
admissible. -/
theorem planeDiscreteCompactAction_admissible (k : ℕ) (hk : 0 < k) :
    @IsAdmissible
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact planeDiscreteCarrier
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance
      (planeDiscreteCompactAction k hk) := by
  letI : ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
    planeOriginalPlaneCompactChart
  intro τ hτsmooth hτirr
  letI : Representation.IsIrreducible τ.ρ := hτirr
  letI : Module.Finite ℂ
      (Representation.IntertwiningMap τ.ρ (planeDiscreteCompactSum k)) :=
    planeDiscreteCompactSum_finite_multiplicity τ.ρ k hk
  let e := planeDiscreteCompactAction_equiv_sum k hk
  let F : (Representation.IntertwiningMap τ.ρ (planeDiscreteCompactSum k)) →ₗ[ℂ]
      (Representation.IntertwiningMap τ.ρ (planeDiscreteCompactAction k hk)) :=
    IntertwiningMap.llcomp τ.ρ (planeDiscreteCompactSum k)
      (planeDiscreteCompactAction k hk) e.symm.toIntertwiningMap
  have hF : Function.Surjective F := by
    intro f
    refine ⟨e.toIntertwiningMap.comp f, ?_⟩
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change e.symm (e (f v)) = f v
    simp
  exact Module.Finite.of_surjective F hF

end ClassicalFPP.SectionFour.RealPlane
