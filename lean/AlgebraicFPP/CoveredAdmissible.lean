import ClassicalFPP.SectionSevenLeviCover
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Admissibility and simplicity for the pullback from an algebraic Levi subgroup. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open SectionFour

variable {B A g h : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] A) h} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q}

/-- Each occurring type descends to the Levi. Its multiplicity is
unchanged, since the map of coordinate algebras is injective. -/
theorem finite_multiplicities_on_cover {V : Type} [AddCommGroup V] [Module ℂ V]
    (φ : B →ₗc[ℂ] (ℂ ⊗[ℝ] A)) (hi : Function.Injective φ)
    (c : TauCeti.Comodule ℂ B V) (hc : FiniteTypeMultiplicities c) :
    HasFiniteMultiplicities (corestrictRationalComodule φ c) := by
  classical
  letI := c
  letI := corestrictRationalComodule φ c
  intro n d hs
  letI := d
  let σ : CompactType A := ⟨n,d,hs⟩
  by_cases ho : σ.Occurs (corestrictRationalComodule φ c)
  · obtain ⟨τ,_,he⟩ := levi_type_descends φ hi c σ ho
    have h : letI := σ.action
        Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A) (Fin σ.dim → ℂ) V) := by
      rw [← he]
      letI := τ.action
      letI := corestrictRationalComodule φ τ.action
      letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) V) := hc τ.dim τ.action τ.simple
      exact Module.Finite.equiv (corestrictHomEquiv_of_injective φ hi τ.action c)
    exact h
  apply Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] Hom ℂ (ℂ ⊗[ℝ] A) (Fin n → ℂ) V)
  intro f
  refine ⟨0,Hom.toLinearMap_injective ?_⟩
  have hf : f.toLinearMap = 0 := by
    by_contra hf
    exact ho ⟨f,hf⟩
  exact hf.symm

namespace PairCover
variable (F : PairCover Γ γ) (Z : Representations.{0} P)

theorem pull_simple (hi : Z.IsIrreducible) : (F.pull Z).IsIrreducible :=
  pairCoordinateTransport_irreducible P Q F.coordinates F.lie.toLieHom F.inclusion F.adjoint
    F.points Z hi F.injective F.lie.surjective

theorem pull_admissible (hc : Z.IsHarishChandra) : HasFiniteMultiplicities (F.pull Z).coaction := by
  rw [F.pull_coaction Z]
  exact finite_multiplicities_on_cover _ F.injective Z.coaction (Z.admissible hc)

end PairCover
end ClassicalFPP.SectionSeven
