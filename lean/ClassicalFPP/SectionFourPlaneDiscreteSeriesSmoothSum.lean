import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalSum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation

/-! Smooth local finiteness of the orthogonal-plane two-string representation. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Matrix.Norms.Operator Manifold ContDiff DirectSum

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

private instance (k : ℕ) : AddCommGroup (planeDiscreteCompactCarrier k) := by
  letI : ∀ n : ℕ, AddCommGroup (planeDiscreteExtremeSpan (k + 2 * n)) :=
    fun _ => inferInstance
  infer_instance

/-- A single homogeneous extreme constituent, embedded in the direct sum. -/
private def planeDiscreteCompactSummand (k n : ℕ) :
    Subrepresentation (planeDiscreteCompactSum k) :=
  ⟨LinearMap.range
      (DirectSum.lof ℂ ℕ (fun m => planeDiscreteExtremeSpan (k + 2 * m)) n),
    by
      intro g v hv
      obtain ⟨w, rfl⟩ := hv
      refine ⟨planeDiscreteExtremeCompactType (k + 2 * n) g w, ?_⟩
      simp [planeDiscreteCompactSum, DirectSum.lmap_lof]⟩

private theorem planeDiscreteCompactSummand_smooth (k n : ℕ) :
    ∃ hS : Module.Finite ℂ (planeDiscreteCompactSummand k n).toSubmodule,
      @IsSmoothFiniteRepresentation
        planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
        planeOriginalPlaneCompact (planeDiscreteCompactSummand k n).toSubmodule
        inferInstance inferInstance inferInstance
        𝓘(ℝ, planeOriginalPlaneCompactModel)
        inferInstance inferInstance planeOriginalPlaneCompactChart
        inferInstance inferInstance inferInstance inferInstance
        hS (planeDiscreteCompactSummand k n).toRepresentation := by
  let S := planeDiscreteCompactSummand k n
  letI : ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
    planeOriginalPlaneCompactChart
  let L := DirectSum.lof ℂ ℕ
    (fun m => planeDiscreteExtremeSpan (k + 2 * m)) n
  have hC : Module.Finite ℂ (planeDiscreteExtremeSpan (k + 2 * n)) := by
    have hSym : Module.Finite ℂ
        (Sym[ℂ]^(k + 2 * n) (Fin 2 → ℂ)) :=
      Classical.choose (Classical.choose_spec
        (exists_planeDiscreteSmoothSymmetricPower (k + 2 * n)))
    letI := hSym
    exact Module.Finite.of_injective
      (planeDiscreteExtremeSpan (k + 2 * n)).subtype Subtype.val_injective
  have hS : Module.Finite ℂ S.toSubmodule := by
    change Module.Finite ℂ (LinearMap.range L)
    letI := hC
    exact Module.Finite.range L
  let C := DirectSum.component ℂ ℕ
    (fun m => planeDiscreteExtremeSpan (k + 2 * m)) n
  let f : S.toRepresentation.IntertwiningMap
      (planeDiscreteExtremeCompactType (k + 2 * n)) :=
    ⟨C.comp S.toSubmodule.subtype, by
      intro g
      apply LinearMap.ext
      intro v
      change C (planeDiscreteCompactSum k g v.val) =
        planeDiscreteExtremeCompactType (k + 2 * n) g (C v.val)
      change ((DirectSum.lmap
        (fun m => planeDiscreteExtremeCompactType (k + 2 * m) g)) v.val) n =
          planeDiscreteExtremeCompactType (k + 2 * n) g (v.val n)
      exact DirectSum.lmap_apply _ _ _⟩
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨x, hx⟩ := a.property
    obtain ⟨y, hy⟩ := b.property
    have hxy : x = y := by
      change C a.val = C b.val at hab
      rw [← hx, ← hy] at hab
      simpa [C, L] using hab
    apply Subtype.ext
    calc
      a.val = L x := hx.symm
      _ = L y := by rw [hxy]
      _ = b.val := hy
  have hSm : @IsSmoothFiniteRepresentation
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact (planeDiscreteExtremeSpan (k + 2 * n))
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      hC (planeDiscreteExtremeCompactType (k + 2 * n)) := by
    exact planeDiscreteExtremeCompactType_smooth (k + 2 * n)
  exact ⟨hS, @isSmoothFiniteRepresentation_of_injective_intertwiner
    planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
    planeOriginalPlaneCompact S.toSubmodule
    (planeDiscreteExtremeSpan (k + 2 * n))
    inferInstance inferInstance inferInstance
    𝓘(ℝ, planeOriginalPlaneCompactModel)
    inferInstance inferInstance planeOriginalPlaneCompactChart
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    S.toRepresentation (planeDiscreteExtremeCompactType (k + 2 * n))
    f hf hS hC hSm⟩

/-- The algebraic sum of the extreme orthogonal constituents is smooth
locally finite under the actual orthogonal-plane action. -/
theorem planeDiscreteCompactSum_smoothLocallyFinite (k : ℕ) :
    @IsSmoothLocallyFinite
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact (planeDiscreteCompactCarrier k)
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      (planeDiscreteCompactSum k) := by
  letI : ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
    planeOriginalPlaneCompactChart
  intro v
  induction v using DirectSum.induction_on with
  | zero =>
      obtain ⟨hS, hs⟩ := planeDiscreteCompactSummand_smooth k 0
      exact ⟨planeDiscreteCompactSummand k 0,
        Submodule.zero_mem _, hS, hs⟩
  | of n w =>
      obtain ⟨hS, hs⟩ := planeDiscreteCompactSummand_smooth k n
      refine ⟨planeDiscreteCompactSummand k n, ?_, hS, hs⟩
      exact ⟨w, rfl⟩
  | add x y hx hy =>
      obtain ⟨S, hxS, hS, hs⟩ := hx
      obtain ⟨T, hyT, hT, ht⟩ := hy
      obtain ⟨hU, hu⟩ := isSmoothFiniteRepresentation_sup S T hS hT hs ht
      refine ⟨S ⊔ T, ?_, hU, hu⟩
      exact (S ⊔ T).toSubmodule.add_mem
        ((show S.toSubmodule ≤ (S ⊔ T).toSubmodule from le_sup_left) hxS)
        ((show T.toSubmodule ≤ (S ⊔ T).toSubmodule from le_sup_right) hyT)

/-- The transported orthogonal-plane action on the two-string space is
smooth locally finite. -/
theorem planeDiscreteCompactAction_smoothLocallyFinite (k : ℕ) (hk : 0 < k) :
    @IsSmoothLocallyFinite
      planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
      planeOriginalPlaneCompact planeDiscreteCarrier
      inferInstance inferInstance inferInstance
      𝓘(ℝ, planeOriginalPlaneCompactModel)
      inferInstance inferInstance planeOriginalPlaneCompactChart
      inferInstance inferInstance inferInstance inferInstance
      (planeDiscreteCompactAction k hk) := by
  let e := planeDiscreteCarrierEquiv k hk
  let f : (planeDiscreteCompactAction k hk).IntertwiningMap
      (planeDiscreteCompactSum k) :=
    ⟨e.toLinearMap, by
      intro g
      apply LinearMap.ext
      intro v
      change e (planeDiscreteCompactAction k hk g v) =
        planeDiscreteCompactSum k g (e v)
      simp [e, planeDiscreteCompactAction, LinearEquiv.conjAlgEquiv_apply]⟩
  have hf : Function.Injective f := e.injective
  exact @IsSmoothLocallyFinite.of_injective
    planeOriginalPlaneCompactModel planeOriginalPlaneCompactModel
    planeOriginalPlaneCompact planeDiscreteCarrier (planeDiscreteCompactCarrier k)
    inferInstance inferInstance inferInstance
    𝓘(ℝ, planeOriginalPlaneCompactModel)
    inferInstance inferInstance planeOriginalPlaneCompactChart
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (planeDiscreteCompactAction k hk) (planeDiscreteCompactSum k)
    (planeDiscreteCompactSum_smoothLocallyFinite k) f hf

end ClassicalFPP.SectionFour.RealPlane
