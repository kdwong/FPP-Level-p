import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.CompactTypeTransport

/-! Realizing irreducible modules in isomorphic coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]

theorem finite_corestriction_equiv
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ : B ≃ₐc[ℂ] C) (ρ : TauCeti.Comodule ℂ B V)
    (hc : FiniteTypeMultiplicities ρ) :
    FiniteTypeMultiplicities (corestrictRationalComodule φ.toBialgHom.toCoalgHom ρ) := by
  letI := ρ
  intro n d _
  let d₀ := corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom d
  have he : corestrictRationalComodule φ.toBialgHom.toCoalgHom d₀ = d :=
    corestrictRationalComodule_equiv_cancel φ.symm d
  letI := d₀
  letI : Module.Finite ℂ (Hom ℂ B (Fin n → ℂ) V) :=
    finite_hom_finite_source ρ hc (Fin n → ℂ) d₀
  rw [← he]
  exact Module.Finite.equiv (corestrictHomEquiv_of_injective
    φ.toBialgHom.toCoalgHom φ.injective d₀ ρ)

theorem realized_coordinates
    (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates C h) [Q.Presentation]
    (φ : B ≃ₐc[ℂ] C) (j : h ≃ₗ⁅ℂ⁆ g)
    (hinc : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
      j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j z))
    (hp : AlgebraicPointsSeparate C) (X : Representations.{u} P)
    (hi : X.IsIrreducible) (hc : X.IsHarishChandra) :
    ∃ U : Representations.{u} Q, U.IsIrreducible ∧ FiniteTypeMultiplicities U.coaction ∧
      letI := U.coaction
      letI := corestrictRationalComodule φ.toBialgHom.toCoalgHom X.coaction
      ∃ F : Hom ℂ C U.V X.V, Function.Bijective F ∧
        (∀ z x, F (U.action z x) = X.action (j z) (F x)) ∧
        ∀ k x, F (atPoint k U.coaction x) =
          atPoint (k.comp φ.toBialgHom.toAlgHom) X.coaction (F x) := by
  let U := pairCoordinateTransport P Q φ.toBialgHom j.toLieHom hinc hadj hp X
  let d := corestrictRationalComodule φ.toBialgHom.toCoalgHom X.coaction
  have he : U.coaction = d :=
    pairCoordinateTransport_coaction P Q φ.toBialgHom j.toLieHom hinc hadj hp X
  have hU : U.IsIrreducible :=
    pairCoordinateTransport_irreducible P Q φ.toBialgHom j.toLieHom hinc hadj hp X
      hi φ.injective j.surjective
  have hfin : FiniteTypeMultiplicities U.coaction := by
    rw [he]
    exact finite_corestriction_equiv φ X.coaction (X.admissible hc)
  have hf : (LinearMap.id : X.V →ₗ[ℂ] X.V).rTensor C ∘ₗ U.coaction.coact =
      d.coact ∘ₗ LinearMap.id := by
    apply colinear_of_algebraicPoints (c := U.coaction) (d := d) hp
    intro k x
    change atPoint k U.coaction x = atPoint k d x
    rw [he]
    rfl
  refine ⟨U,hU,hfin,?_⟩
  letI := U.coaction
  letI := d
  refine ⟨⟨LinearMap.id,hf⟩,Function.bijective_id,fun _ _ ↦ rfl,?_⟩
  intro k x
  change atPoint k U.coaction x = atPoint (k.comp φ.toBialgHom.toAlgHom) X.coaction x
  rw [he]
  exact pairCoordinate_corestrict_atPoint φ.toBialgHom X.coaction k x

end ClassicalFPP.SectionFour
