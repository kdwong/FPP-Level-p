import ClassicalFPP.DeformationPolynomialInertia
import ClassicalFPP.HermitianRestriction

noncomputable section

open scoped Polynomial ComplexConjugate

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A finite-dimensional family of nondegenerate Hermitian forms has
constant inertia if its real coefficients are polynomial in a continuous
real parameter on a connected space. The indices are those of the
associated real quadratic form. -/
theorem hermitian_inertia_eq_of_realPolynomial
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] [FiniteDimensional ℂ V]
    (r : T → ℝ) (hr : Continuous r) (H : T → V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hnd : ∀ t, (H t).Nondegenerate)
    (hpoly : ∀ v w, ∃ p : ℝ[X], ∀ t, p.eval (r t) = (H t v w).re) (s t : T) :
    let Q (u : T) := (hermitianRealPart (H u)).toQuadraticMap
    sigPos (Q s) = sigPos (Q t) ∧ sigNeg (Q s) = sigNeg (Q t) := by
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let Q (u : T) := (hermitianRealPart (H u)).toQuadraticMap
  have hsym (u : T) (v w : V) : hermitianRealPart (H u) v w = hermitianRealPart (H u) w v := by
    simpa only [hermitianRealPart_apply, Complex.conj_re] using congrArg Complex.re ((hs u).eq v w)
  have hassoc (u : T) : QuadraticMap.associatedHom ℝ (Q u) = hermitianRealPart (H u) :=
    QuadraticMap.associated_left_inverse ℝ (hsym u)
  have hrad (u : T) : (Q u).radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_associated, hassoc]
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply (hnd u).1 v
    intro w
    have h (z : V) : (H u v z).re = 0 := by
      have h' := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) z
      exact h'
    apply Complex.ext (h w)
    simpa using h (Complex.I • w)
  apply deformation_inertia_eq_of_spanning_polynomial_gram Q (Module.finrank ℝ V)
    (fun _ ↦ rfl) hrad r hr (fun _ ↦ (id : V → V)) (fun _ ↦ by simp) ?_ s t
  intro v w
  obtain ⟨p, hp⟩ := hpoly v w
  refine ⟨p.map Complex.ofRealHom, fun u ↦ ?_⟩
  rw [hassoc]
  change (H u v w).re = ((p.map Complex.ofRealHom).eval (r u : ℂ)).re
  have hmap : (p.map Complex.ofRealHom).eval (r u : ℂ) =
      ((p.eval (r u) : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom (r u)
  rw [hmap, Complex.ofReal_re, hp]

end ClassicalFPP
