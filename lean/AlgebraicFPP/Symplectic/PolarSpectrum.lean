import AlgebraicFPP.Symplectic.PolarInterpolation
import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Positive spectrum of locally finite, positive self-adjoint operators. -/

noncomputable section
open Module
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity.PositiveSpectrum

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : End ℂ V} {U : End ℂ W}

/-- An intertwiner carries the span of the positive eigenspaces into
the analogous span for the target operator. -/
theorem map_mem (h : PositiveSpectrum T) (f : V →ₗ[ℂ] W) (hf : ∀ v, f (T v) = U (f v))
    (x : V) : f x ∈ ⨆ t : ℝ, U.eigenspace (Complex.exp (t : ℂ)) := by
  induction x using h.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | eig t a ha =>
    refine (le_iSup (fun u : ℝ ↦ U.eigenspace (Complex.exp (u : ℂ))) t) ?_
    exact End.mem_eigenspace_iff.mpr (by rw [← hf, ha, map_smul])

/-- A quotient of an algebraic direct sum of positive eigenspaces has
the same property. -/
theorem quotient (h : PositiveSpectrum T) (f : V →ₗ[ℂ] W)
    (hf : ∀ v, f (T v) = U (f v)) (hs : Function.Surjective f) :
    PositiveSpectrum U := by
  apply top_unique
  intro w _
  obtain ⟨x, rfl⟩ := hs w
  exact h.map_mem f hf x

/-- The finite-dimensional spectral theorem in a positive Hermitian space. -/
theorem of_finite [FiniteDimensional ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (ht : ∀ v w, b (T v) w = b v (T w)) (hp : ∀ v ≠ 0, 0 < (b v (T v)).re) :
    PositiveSpectrum T := by
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore b hs hb
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have hT : T.IsSymmetric := fun x y ↦ ht x y
  have htop : (⨆ μ : T.Eigenvalues, T.eigenspace μ.val) = ⊤ :=
    hT.direct_sum_isInternal.submodule_iSup_eq_top
  apply top_unique
  rw [← htop]
  refine iSup_le fun μ ↦ ?_
  have hr : (μ.val.re : ℂ) = μ.val := Complex.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self μ.property)
  obtain ⟨v, hv, hn⟩ := End.HasEigenvalue.exists_hasEigenvector
    (f := T) (μ := μ.val) μ.property
  have hpos := hp v hn
  rw [End.mem_eigenspace_iff.mp hv, map_smul, smul_eq_mul, ← hr, Complex.re_ofReal_mul] at hpos
  have hμ : 0 < μ.val.re := (mul_pos_iff_of_pos_right (hb v hn)).mp hpos
  have he : Complex.exp ((Real.log μ.val.re : ℝ) : ℂ) = μ.val := by
    rw [← Complex.ofReal_exp, Real.exp_log hμ, hr]
  exact le_iSup_of_le (Real.log μ.val.re) (by rw [he])

/-- Local finiteness suffices. Each finite-dimensional invariant
subspace has the restricted positive form. -/
theorem of_locally_finite
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (ht : ∀ v w, b (T v) w = b v (T w)) (hp : ∀ v ≠ 0, 0 < (b v (T v)).re)
    (hf : ∀ v : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ v ∈ S ∧
      ∀ w ∈ S, T w ∈ S) :
    PositiveSpectrum T := by
  apply top_unique
  intro v _
  obtain ⟨S, fd, hv, hS⟩ := hf v
  let U : End ℂ S := T.restrict hS
  let c := (b.comp S.subtype).compl₂ S.subtype
  have he (x : S) (hx : x ≠ 0) : x.val ≠ 0 := fun e ↦ hx (Subtype.ext e)
  have hu : PositiveSpectrum U := of_finite c
    ⟨fun x y ↦ hs.eq x.val y.val⟩ (fun x hx ↦ hb x.val (he x hx))
    (fun x y ↦ ht x.val y.val) (fun x hx ↦ hp x.val (he x hx))
  exact hu.map_mem (U := T) S.subtype (fun _ ↦ rfl) ⟨v, hv⟩

end ClassicalFPP.CompactMultiplicity.PositiveSpectrum
