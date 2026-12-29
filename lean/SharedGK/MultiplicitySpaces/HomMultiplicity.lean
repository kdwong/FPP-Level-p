import SharedGK.MultiplicitySpaces.MultiplicitySignatures
import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.FiniteHermitianAdjoint
import ClassicalFPP.HermitianMultiplicityTrace
import ClassicalFPP.SimpleRationalTrace
import ClassicalFPP.RationalHermitianAdjoint

/-! The multiplicity form of an invariant Hermitian form. -/

noncomputable section

namespace ClassicalFPP.ABPTV

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate

variable {A U W : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The underlying linear maps of the compact intertwiners. -/
def typeEvaluation (a : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A W) :
    linearIntertwiners a d →ₗ[ℂ] U →ₗ[ℂ] W := by
  letI := a
  letI := d
  exact { toFun := fun f ↦ f.toLinearMap
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }

/-- Schur's lemma gives the tensor factor of an invariant form on a simple compact
type. Its value is the adjoint-composition trace divided by the type dimension. -/
theorem exists_multiplicityForm [FiniteDimensional ℂ U]
    (γ : CoordinateConjugation A) (hA : AlgebraicPointsSeparate A)
    (a : TauCeti.Comodule ℂ A U) (d : TauCeti.Comodule ℂ A W)
    (hs : letI := a; Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ A U, S = ⊥ ∨ S = ⊤)
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ u, u ≠ 0 → 0 < (p u u).re)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hi : ∀ (s : WithConv (A →ₐ[ℂ] ℂ)) x y,
      p (atPoint (γ.point s).ofConv a x) (atPoint s.ofConv a y) = p x y)
    (hb : ∀ (s : WithConv (A →ₐ[ℂ] ℂ)) x y,
      b (atPoint (γ.point s).ofConv d x) (atPoint s.ofConv d y) = b x y) :
    ∃ m, IsMultiplicityForm (typeEvaluation a d) b m := by
  letI := a
  letI := d
  letI : AddCommGroup (Hom ℂ A U W) := Module.addCommMonoidToAddCommGroup ℂ
  have hnd := (nondegenerate_of_diagonal_positive p hpos).2
  let E := typeEvaluation a d
  have ha (f : Hom ℂ A U W) : ∃ l : W →ₗ[ℂ] U, ∀ x y, p x (l y) = b (E f x) y :=
    exists_finiteHermitianAdjoint p hnd b (E f)
  let m := hermitianMultiplicityTraceForm p hnd b E ha
  refine ⟨(Module.finrank ℂ U : ℂ)⁻¹ • m, p, ?_, ?_⟩
  · intro x hx
    refine ⟨(p x x).re, hpos x hx, Complex.ext rfl ?_⟩
    exact Complex.conj_eq_iff_im.mp (hp.eq x x)
  · intro f g v w
    obtain ⟨l, hl⟩ := ha f
    let t : Hom ℂ A W U := ⟨l, hermitianAdjoint_colinear γ hA a d p hnd b hi hb f l hl⟩
    have htrace := hermitianMultiplicityTraceForm_eq_trace p hnd b E ha f g l hl
    refine (simple_multiplicity_pairing_eq_trace hA hs p b f g t hl v w).trans ?_
    change LinearMap.trace ℂ U (l.comp (E g)) / (Module.finrank ℂ U : ℂ) * p v w =
      ((Module.finrank ℂ U : ℂ)⁻¹ * m f g) * p v w
    rw [← htrace, div_eq_inv_mul]

end ClassicalFPP.ABPTV
