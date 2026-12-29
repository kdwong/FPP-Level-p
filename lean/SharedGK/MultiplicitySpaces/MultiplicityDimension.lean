import SharedGK.MultiplicitySpaces.MultiplicityNondegenerate
import SharedGK.HermitianForms.HermitianInertiaDimension
import SharedGK.MultiplicitySpaces.MultiplicityNormalization

/-! The positive and negative multiplicities of §2.1. -/

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open Representation.IntertwiningMap (toLinearMapl)

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {A g U : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] {P : GKCoordinates A g}

/-- Let Y be a Harish-Chandra module with a nondegenerate invariant
Hermitian form and let U be a simple compact type. Every multiplicity
form on Hom(U,Y) is Hermitian and nondegenerate. Its positive and negative
indices sum to the dimension of Hom(U,Y), independently of normalization. -/
theorem compact_signature_dimension (R : P.Presentation) (hr : IsLinearlyReductive.{0} A)
    (Y : HC.{0} R.pair) (τ : TauCeti.Comodule ℂ A U)
    (hs : letI := τ; Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ A U, S = ⊥ ∨ S = ⊤)
    (γ : CoordinateConjugation A)
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ u, u ≠ 0 → 0 < (p u u).re)
    (hi : ∀ (s : WithConv (A →ₐ[ℂ] ℂ)) x y,
      p (atPoint (γ.point s).ofConv τ x) (atPoint s.ofConv τ y) = p x y)
    (b : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ)
    (hb : letI := R
          let d := Representations.coaction (P := P) Y.obj
          ∀ (s : WithConv (A →ₐ[ℂ] ℂ)) x y,
            b (atPoint (γ.point s).ofConv d x) (atPoint s.ofConv d y) = b x y)
    (hsym : b.IsSymm) (hnd : b.SeparatingLeft) :
    let E := toLinearMapl (R.action τ) Y.obj.compactAction
    (∃ m, IsMultiplicityForm E b m) ∧
      ∀ m, IsMultiplicityForm E b m → m.IsSymm ∧ m.Nondegenerate ∧
        (inertia m ⊤).1 + (inertia m ⊤).2 =
          Module.finrank ℂ ((R.action τ).IntertwiningMap Y.obj.compactAction) := by
  letI := R
  letI : Nontrivial U := hs.1
  letI := finite_compact_copies R τ Y
  let d := Representations.coaction (P := P) Y.obj
  let E := toLinearMapl (R.action τ) Y.obj.compactAction
  obtain ⟨e, he⟩ := exists_copy_equiv R Y.obj τ
  obtain ⟨n, hn⟩ := exists_multiplicityForm γ R.separates τ d hs p hp hpos b hi hb
  refine ⟨⟨_, hn.reindex (E' := E) e he⟩, ?_⟩
  intro m hm
  have hms := hm.isSymm hsym
  have hmn := hm.nondegenerate_of_compact γ R.separates hr τ d e he hs p hpos hi hb hsym hnd
  exact ⟨hms, hmn, inertia_add_eq_finrank hms hmn.2⟩

end ClassicalFPP.ABPTV
