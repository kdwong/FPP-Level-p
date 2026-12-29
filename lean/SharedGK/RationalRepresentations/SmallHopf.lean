import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.Reductivity
import ClassicalFPP.InjectiveCorestriction
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.Algebra.Module.ULift

/-! # Coordinate quotients of an affine algebraic group -/

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.ABPTV

universe u

section Quotient
variable {A : Type} {B : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] (q : A →ₐc[ℂ] B)

/-- The coordinate algebra of a closed subgroup, in the same universe as the group. -/
abbrev quotientRing := A ⧸ (TauCeti.HopfIdeal.ker q).toIdeal

instance [Algebra.FiniteType ℂ A] : Algebra.FiniteType ℂ (quotientRing q) :=
  Algebra.FiniteType.of_surjective
    (Bialgebra.Quotient.mkBialgHom (R := ℂ) (TauCeti.HopfIdeal.ker q).toIdeal).toAlgHom
    (Bialgebra.Quotient.mkBialgHom_surjective (R := ℂ) _)

def quotientEquiv (hq : Function.Surjective q) : quotientRing q ≃ₐc[ℂ] B := by
  let j : quotientRing q →ₐc[ℂ] B :=
    Bialgebra.Quotient.liftBialgHom _ q (TauCeti.HopfIdeal.ker_toIdeal q).le
  refine BialgEquiv.ofBijective j ⟨(injective_iff_map_eq_zero j).mpr ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q a = 0 → _
    intro ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((TauCeti.HopfIdeal.mem_ker _).mpr ha)
  · intro b
    obtain ⟨a, rfl⟩ := hq b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

end Quotient

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

private def toTransport {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (c : TauCeti.Comodule ℂ A V) (e : W ≃ₗ[ℂ] V) :
    letI := c
    letI := transport c e
    Hom ℂ A V W := by
  letI := c
  letI := transport c e
  refine ⟨e.symm.toLinearMap, LinearMap.ext fun v ↦ ?_⟩
  change (e.rTensor A).symm (c.coact v) = (e.rTensor A).symm (c.coact (e (e.symm v)))
  rw [LinearEquiv.apply_symm_apply]

/-- Splittings in an arbitrary universe give splittings for ordinary finite-dimensional
representations. -/
theorem reductive_small (h : IsLinearlyReductive.{u} A) : IsLinearlyReductive.{0} A := by
  intro V W _ _ _ _ c d _ q hq
  let e : ULift.{u} V ≃ₗ[ℂ] V := ULift.moduleEquiv
  let f : ULift.{u} W ≃ₗ[ℂ] W := ULift.moduleEquiv
  letI := Module.Finite.equiv e.symm
  letI := transport c e
  letI := transport d f
  let Q := (toTransport d f).comp (q.comp (transportHom c e))
  have hQ : Function.Surjective Q := f.symm.surjective.comp (hq.comp e.surjective)
  obtain ⟨s, hs⟩ := h _ _ Q hQ
  refine ⟨(transportHom c e).comp (s.comp (toTransport d f)), fun w ↦ ?_⟩
  exact congrArg f (hs (f.symm w))

theorem reductive_subalgebra (q : A →ₐc[ℂ] B) (hq : Function.Injective q)
    (h : IsLinearlyReductive.{u} B) : IsLinearlyReductive.{u} A := by
  intro V W _ _ _ _ c d _ f hf
  letI := corestrictRationalComodule q.toCoalgHom c
  letI := corestrictRationalComodule q.toCoalgHom d
  let F : Hom ℂ B V W := ⟨f.toLinearMap, (corestrict_colinear_iff q.toCoalgHom hq c d _).mpr f.map_coact⟩
  obtain ⟨s, hs⟩ := h V W F hf
  exact ⟨⟨s.toLinearMap, (corestrict_colinear_iff q.toCoalgHom hq d c _).mp s.map_coact⟩, hs⟩

end ClassicalFPP.ABPTV
