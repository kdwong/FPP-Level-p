import SharedGK.SimpleObjects
import SharedGK.Reductivity
import SharedGK.Subobjects
import SharedGK.Multiplicities

/-! Descent of admissibility to subquotients. -/

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {L M : GKModule.{u} P}

local instance {V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ A V W) := Module.addCommMonoidToAddCommGroup ℂ

/-- Finiteness descends along a joint subquotient. The source need
neither be simple nor be finitely generated over the enveloping algebra. -/
theorem admissible_of_subquotient (hred : IsLinearlyReductive.{u} A)
    (hsub : GKModule.IsSubquotient L M) (hfinite : FiniteTypeMultiplicities M.coaction) :
    FiniteTypeMultiplicities L.coaction := by
  intro m τ hτ
  obtain ⟨S, i, q, hi, hq⟩ := hsub
  let _ := τ
  let _ := M.coaction
  let _ := S.coaction
  let _ := L.coaction
  let _ : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A (Fin m → ℂ) M.V) := hfinite m τ hτ
  let i₀ := toComoduleHom (morphism_intertwines i)
  let q₀ := toComoduleHom (morphism_intertwines q)
  let _ : FiniteDimensional ℂ (TauCeti.Comodule.Hom ℂ A (Fin m → ℂ) S.V) :=
    FiniteDimensional.of_injective (RationalComodule.postcompose (U := Fin m → ℂ) i₀)
      (RationalComodule.postcompose_injective i₀ hi)
  exact Module.Finite.of_surjective (RationalComodule.postcompose (U := Fin m → ℂ) q₀)
    (RationalComodule.postcompose_surjective hred q₀ hq)

/-- The joint actions are already specified. Reductivity supplies the
compact splitting, and joint simplicity supplies finite generation. -/
theorem harishChandra_of_simple_subquotient (R : P.toGKCoordinates.Presentation)
    (hL : L.IsIrreducible) (hsub : GKModule.IsSubquotient L M)
    (hfinite : FiniteTypeMultiplicities M.coaction) : L.IsHarishChandra :=
  (L.isHC_iff_of_simple R hL).mpr (admissible_of_subquotient R.linearReductivity hsub hfinite)

/-- Coordinate version for arbitrary Hopf algebras with separating points.
No connectedness or finiteness of the tangent space is needed. -/
theorem harishChandra_of_separating_points (hA : AlgebraicPointsSeparate A)
    (hred : IsLinearlyReductive.{u} A) (hL : L.IsIrreducible)
    (hsub : GKModule.IsSubquotient L M)
    (hfinite : FiniteTypeMultiplicities M.coaction) : L.IsHarishChandra := by
  cases P.realization with
  | algebraic R => exact harishChandra_of_simple_subquotient R hL hsub hfinite
  | schematic _ =>
    exact L.isHarishChandra_iff.mpr
      ⟨L.finite_of_simple (MonoidHom.id (WithConv (A →ₐ[ℂ] ℂ)))
        (fun a b e ↦ hA a b fun p ↦ e (WithConv.toConv p)) hL,
        admissible_of_subquotient hred hsub hfinite⟩

end ClassicalFPP.GKModule
