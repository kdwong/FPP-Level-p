import AlgebraicFPP.SphereGrading
import Mathlib.LinearAlgebra.Trace

/-! The trace of the grading on the actual inducing radical. -/

noncomputable section
open Module LieAlgebra
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere.OrthogonalFrame

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NormalizedData

variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (F : OrthogonalFrame ι g)


variable [Fintype ι]

/-- The transverse root vectors are independent. Bracketing their
noncompact parts with the rotations isolates each coefficient. -/
theorem positive_independent (h : F.Full) (θ : g →ₗ[ℂ] g)
    (hx : ∀ i, θ (F.X i) = - F.X i) (hj : ∀ i j, θ (F.J i j) = F.J i j) :
    LinearIndependent ℂ F.positive := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  let p := (ad ℂ g (F.J none (some j))).comp (θ - LinearMap.id)
  have hp (i : ι) : p (F.positive i) = if i = j then (2 : ℂ) • F.X none else 0 := by
    have he : θ (F.positive i) - F.positive i = -(2 : ℂ) • F.X (some i) := by
      rw [positive,map_sub,hx,hj]
      module
    change ⁅F.J none (some j), θ (F.positive i) - F.positive i⁆ = _
    rw [he,lie_smul,F.rotates]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij,Ne.symm hij]
  have hh := congrArg p hc
  simp only [map_sum,map_smul,map_zero,hp] at hh
  have he (i : ι) : c i • (if i = j then (2 : ℂ) • F.X none else 0) =
      if i = j then c i • ((2 : ℂ) • F.X none) else 0 := by split <;> simp
  have hv : c j • ((2 : ℂ) • F.X none) = 0 := by simpa [he] using hh
  exact (smul_eq_zero.mp hv).resolve_right (smul_ne_zero two_ne_zero h.nonzero)

theorem axial_mem_span (h : F.Full) (x : g)
    (hx : x ∈ nonnegativeAdjointSubalgebra (F.X none)) :
    ⁅F.X none,x⁆ ∈ Submodule.span ℂ (Set.range F.positive) := by
  have he := F.nonnegative_le_span h hx
  clear hx
  induction he using Submodule.span_induction with
  | zero => simp
  | add x y _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul t x _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    rcases hx with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · simp
    · change ⁅F.X none,F.positive i⁆ ∈ _
      rw [F.axial_positive h]
      exact Submodule.subset_span ⟨i,rfl⟩
    · rw [F.axial_transverse]; exact Submodule.zero_mem _

/-- The image of the grading on an invariant subspace between the
positive and nonnegative parts is precisely the positive root space.
Consequently its trace is the multiplicity of the restricted root. -/
theorem trace_axial (h : F.Full) (hl : LinearIndependent ℂ F.positive)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (u : V →ₗ[ℂ] g) (hu : Function.Injective u) (T : End ℂ V)
    (ht : ∀ v, u (T v) = ⁅F.X none,u v⁆)
    (hp : ∀ i, F.positive i ∈ LinearMap.range u)
    (hq : ∀ v, u v ∈ nonnegativeAdjointSubalgebra (F.X none)) :
    LinearMap.trace ℂ V T = (Fintype.card ι : ℂ) := by
  let S := Submodule.span ℂ (Set.range F.positive)
  have hs (v : V) : u (T v) ∈ S := by
    rw [ht]
    exact F.axial_mem_span h _ (hq v)
  have hi (x : g) (hx : x ∈ S) : ⁅F.X none,x⁆ = x := by
    induction hx using Submodule.span_induction with
    | zero => exact lie_zero _
    | add x y _ _ ha hb => rw [lie_add,ha,hb]
    | smul t x _ ha => rw [lie_smul,ha]
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact F.axial_positive h i
  have hj (v : V) : T (T v) = T v := hu ((ht _).trans (hi _ (hs v)))
  have he : (LinearMap.range T).map u = S := by
    apply le_antisymm
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact hs v
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      obtain ⟨v,hv⟩ := hp i
      exact ⟨T v, LinearMap.mem_range_self _ _, by rw [ht,hv,F.axial_positive h]⟩
  have hf := (Submodule.equivMapOfInjective u hu (LinearMap.range T)).finrank_eq
  rw [he] at hf
  have hd : finrank ℂ (LinearMap.range T) = Fintype.card ι :=
    hf.trans (finrank_span_eq_card hl)
  have hc : T.rangeRestrict.comp (LinearMap.range T).subtype = LinearMap.id := by
    refine LinearMap.ext ?_
    rintro ⟨_,v,rfl⟩
    exact Subtype.ext (hj v)
  have tr := LinearMap.trace_comp_comm' T.rangeRestrict (LinearMap.range T).subtype
  rw [hc,LinearMap.trace_id,hd] at tr
  exact tr

end ClassicalFPP.OrdinaryInduction.Angular.Sphere.OrthogonalFrame
