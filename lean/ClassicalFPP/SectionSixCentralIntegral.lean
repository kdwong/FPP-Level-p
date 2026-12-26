import ClassicalFPP.SectionSixMovingRay
import ClassicalFPP.SectionThreeCentralFactor

/-! The fixed intertwiner on the intermediate Levi of Proposition 6.4. -/

noncomputable section
open MeasureTheory Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum
variable (R : IntegralDatum) (I : Finset (Fin R.f))

/-- Logarithms on the split centers. The coordinates of the planes are
logarithms of absolute determinants. -/
abbrev SplitPoint := (Fin R.f ⊕ Fin R.r) → ℂ

def direction : Dual ℂ R.SplitPoint := ∑ i ∈ I, LinearMap.proj (.inl i)

def exponent (t : ℝ) : Dual ℂ R.SplitPoint :=
  (∑ i, (R.lineAt I t i : ℂ) • LinearMap.proj (.inl i)) +
  (∑ i, (R.y i : ℂ) • LinearMap.proj (.inr i))

theorem exponent_affine (t : ℝ) :
    R.exponent I t = R.exponent I 0 + (t : ℂ) • R.direction I := by
  unfold exponent direction
  rw [add_right_comm, Finset.smul_sum]
  congr 1
  have hI : I = Finset.univ.filter (· ∈ I) := by ext; simp
  conv_rhs => rhs; arg 1; rw [hI]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · rw [lineAt_moving hi, lineAt_zero, Complex.ofReal_add, if_pos hi, add_smul]
  rw [lineAt_fixed hi, lineAt_zero, if_neg hi, add_zero]

/-- Differences between moving coordinates, and all fixed coordinates.
These are the split directions in the derived part of the intermediate Levi. -/
def internalSpan : Submodule ℂ R.SplitPoint :=
  Submodule.span ℂ
    ({x | ∃ i ∈ I, ∃ j ∈ I, x = Pi.single (.inl i) 1 - Pi.single (.inl j) 1} ∪
      {x | ∀ i ∈ I, x (.inl i) = 0})

theorem direction_internal :
    (R.direction I).comp (R.internalSpan I).subtype = 0 := by
  have h : R.internalSpan I ≤ LinearMap.ker (R.direction I) := by
    rw [internalSpan, Submodule.span_le]
    rintro x (⟨i, hi, j, hj, rfl⟩ | h)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, direction,
        LinearMap.sum_apply, LinearMap.sum_apply]
      simp [Pi.single_apply, hi, hj]
    rw [SetLike.mem_coe, LinearMap.mem_ker, direction, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ h i hi
  exact LinearMap.ext fun x ↦ h x.property

variable {R I} {M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- A scalar coefficient of the intermediate intertwiner in a convergence
chamber and at a common regular value. The auxiliary displacement ζ is
used for meromorphic continuation. -/
structure CentralIntegral (R : IntegralDatum) (I : Finset (Fin R.f))
    (B : Set.Ici (0 : ℝ) → M →ₗ[ℂ] N) where
  Ω : Type
  measurable : MeasurableSpace Ω
  measure : @Measure Ω measurable
  logarithm : Ω → R.SplitPoint
  internal : ∀ n, logarithm n ∈ R.internalSpan I
  ζ : Dual ℂ R.SplitPoint
  parameter : ℂ
  family : ℂ → ℂ → M →ₗ[ℂ] N
  value : ∀ t, B t = family (t.val : ℂ) parameter
  kernel : Dual ℂ N → ℝ → M → Ω → ℂ
  integral : letI := measurable
    ∀ (φ : Dual ℂ N) (v : ℂ) (s : ℝ), 0 < s → ∀ m, φ (family v s m) =
      ∫ n, Complex.exp ((R.exponent I 0 + (s : ℂ) • ζ + v • R.direction I)
        (logarithm n)) * kernel φ s m n ∂measure
  meromorphic : ∀ (φ : Dual ℂ N) v m, MeromorphicOn (fun s ↦ φ (family v s m)) Set.univ
  regular : ∀ (φ : Dual ℂ N) (t : Set.Ici (0 : ℝ)) m,
    ContinuousAt (fun s ↦ φ (family (t.val : ℂ) s m)) parameter

include R I in
theorem CentralIntegral.constant {B : Set.Ici (0 : ℝ) → M →ₗ[ℂ] N}
    (F : R.CentralIntegral I B) (t : Set.Ici (0 : ℝ)) :
    B t = B ⟨0, by simp⟩ := by
  let _ := F.measurable
  rw [F.value, F.value]
  apply LinearMap.ext
  intro m
  apply (Module.Free.chooseBasis ℂ N).eval_injective
  apply LinearMap.ext
  intro φ
  have ha (n) : F.logarithm n ∈ (R.internalSpan I).subtype.range :=
    ⟨⟨_, F.internal n⟩, rfl⟩
  have h := SectionThree.meromorphic_central_twist_operator_constant F.measure
    (R.internalSpan I).subtype (R.exponent I 0) F.ζ (R.direction I) (R.direction_internal I)
    F.logarithm ha (F.kernel φ) (fun v s ↦ φ.comp (F.family v s))
    (F.integral φ) (F.meromorphic φ) (t.val : ℂ) F.parameter
    (F.regular φ t) (by simpa only [Complex.ofReal_zero, LinearMap.comp_apply] using! F.regular φ ⟨0, by simp⟩)
  simpa only [Complex.ofReal_zero, LinearMap.comp_apply, Module.Dual.eval_apply] using
    LinearMap.congr_fun h m

end ClassicalFPP.SectionSix.IntegralDatum
