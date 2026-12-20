import ClassicalFPP.HermitianRestriction
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

set_option maxHeartbeats 400000

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section RealRestriction

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The real and complex orthogonal complements agree for a complex subspace. -/
theorem hermitianRealPart_orthogonal (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ V) :
    (hermitianRealPart b).orthogonal (S.restrictScalars ℝ) =
      (S.orthogonalBilin b).restrictScalars ℝ := by
  ext v
  change (∀ x ∈ S, (b x v).re = 0) ↔ ∀ x ∈ S, b x v = 0
  constructor
  · intro hv x hx
    apply Complex.ext (hv x hx)
    have h := hv (Complex.I • x) (S.smul_mem Complex.I hx)
    simpa using h
  · intro hv x hx
    exact congrArg Complex.re (hv x hx)

end RealRestriction

/-- A positive finite-dimensional Hermitian form gives the actual algebraic
orthogonal complement of every complex subspace. -/
theorem isCompl_hermitianOrthogonal_of_positive [FiniteDimensional ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < (b v v).re) (S : Submodule ℂ V) :
    IsCompl S (S.orthogonalBilin b) := by
  letI : Module ℝ V := Module.restrictScalars ℝ ℂ V
  letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  letI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have hs : (hermitianRealPart b).IsSymm := ⟨fun x y ↦ by
    simpa using congrArg Complex.re (hb.eq x y)⟩
  have hr : (hermitianRealPart b).IsRefl := fun x y h ↦ (hs.eq y x).trans h
  have hd : Disjoint (S.restrictScalars ℝ)
      ((hermitianRealPart b).orthogonal (S.restrictScalars ℝ)) := by
    apply Submodule.disjoint_def.mpr
    intro v hv ho
    by_contra hn
    exact (ne_of_gt (hpos v hn)) (ho v hv)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr).mpr hd
  apply (Submodule.isCompl_restrictScalars_iff (S := ℝ)).mp
  rw [← hermitianRealPart_orthogonal b S]
  exact hc

variable (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (S : Submodule ℂ V)
  (hS : IsCompl S (S.orthogonalBilin b))

/-- The section of the actual quotient determined by its actual orthogonal
complement; no independent identification is chosen. -/
def hermitianQuotientSection : (V ⧸ S) →ₗ[ℂ] V :=
  (S.orthogonalBilin b).subtype.comp
    (S.quotientEquivOfIsCompl (S.orthogonalBilin b) hS).toLinearMap

@[simp] theorem hermitianQuotientSection_mkQ (q : V ⧸ S) :
    S.mkQ (hermitianQuotientSection b S hS q) = q :=
  Submodule.mk_quotientEquivOfIsCompl_apply
    (p := S) (q := S.orthogonalBilin b) hS q

theorem hermitianQuotientSection_mem (q : V ⧸ S) :
    hermitianQuotientSection b S hS q ∈ S.orthogonalBilin b :=
  (S.quotientEquivOfIsCompl (S.orthogonalBilin b) hS q).property

/-- The Hermitian form on the actual quotient, using its orthogonal section. -/
def hermitianQuotientForm : (V ⧸ S) →ₗ⋆[ℂ] (V ⧸ S) →ₗ[ℂ] ℂ :=
  (b.comp (hermitianQuotientSection b S hS)).compl₂ (hermitianQuotientSection b S hS)

@[simp] theorem hermitianQuotientForm_apply (q r : V ⧸ S) :
    hermitianQuotientForm b S hS q r =
      b (hermitianQuotientSection b S hS q) (hermitianQuotientSection b S hS r) := rfl

theorem hermitianQuotientForm_symm (hb : b.IsSymm) :
    (hermitianQuotientForm b S hS).IsSymm :=
  ⟨fun q r ↦ hb.eq _ _⟩

theorem hermitianQuotientForm_positive
    (hpos : ∀ v, v ≠ 0 → 0 < (b v v).re) (q : V ⧸ S) (hq : q ≠ 0) :
    0 < (hermitianQuotientForm b S hS q q).re := by
  apply hpos
  intro hz
  apply hq
  have h := congrArg S.mkQ hz
  simpa only [hermitianQuotientSection_mkQ, map_zero] using h

section Adjoint

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The adjoint on the quotient is the ORIGINAL adjoint followed by the
ACTUAL quotient, including for indefinite or degenerate inducing forms. -/
theorem hermitianQuotient_adjoint
    (K : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (F : (V ⧸ S) →ₗ[ℂ] U) (A : U →ₗ[ℂ] V)
    (hadj : ∀ v a, b v (A a) = K (F (S.mkQ v)) a) :
    ∀ q a, hermitianQuotientForm b S hS q ((S.mkQ.comp A) a) = K (F q) a := by
  intro q a
  have hm : A a ∈ S.orthogonalBilin b := by
    intro v hv
    rw [hadj]
    have hp : S.mkQ v = 0 := by
      apply LinearMap.mem_ker.mp
      simpa only [Submodule.ker_mkQ] using hv
    simp only [hp, map_zero, LinearMap.zero_apply]
  have hs : hermitianQuotientSection b S hS (S.mkQ (A a)) = A a :=
    congrArg Subtype.val
      (Submodule.quotientEquivOfIsCompl_apply_mk_right
        (p := S) (q := S.orthogonalBilin b) hS ⟨A a, hm⟩)
  change b (hermitianQuotientSection b S hS q)
    (hermitianQuotientSection b S hS (S.mkQ (A a))) = _
  rw [hs, hadj, hermitianQuotientSection_mkQ]

omit b hS in
/-- Cyclicity transfers the trace to the ACTUAL quotient and its ACTUAL
quotient adjoint. The coefficient space need not be finite-dimensional. -/
theorem trace_comp_actualQuotient [FiniteDimensional ℂ V]
    (A : U →ₗ[ℂ] V) (F : (V ⧸ S) →ₗ[ℂ] U) :
    LinearMap.trace ℂ V (A.comp (F.comp S.mkQ)) =
      LinearMap.trace ℂ (V ⧸ S) ((S.mkQ.comp A).comp F) := by
  simpa only [LinearMap.comp_assoc] using
    (LinearMap.trace_comp_comm' S.mkQ (A.comp F))

end Adjoint

end ClassicalFPP

