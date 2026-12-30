import SharedGK.Modules.Basic
import AlgebraicFPP.SpinTorusIntegralAxes
import AlgebraicFPP.IntegralOrthogonalShortAxis

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionSeven

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {Q : CartanPair A g}

open SectionSix Module
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The compact coordinates may be a subset of the full orthogonal
coordinates. All half rotations are equal. This also applies to two
odd blocks, for which the remaining coordinate is split. -/
theorem spin_torus_of_full_chart :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    ∀ (E : (𝔤) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)),
    (∀ t, E (P.inclusion t) = Q.inclusion t) →
    ∀ (D : CompactWeightData Q) (b : Basis I ℂ D.h)
      (C : PositiveCartan (ℂ ⊗[ℝ] g)) (a : Basis J ℂ C.h) (U : Type),
    Set.range C.rootSystem.root = compactRowCoordinateRoots U a.dualBasis →
    ∀ (ι : I ↪ J), (∀ i, (a (ι i)).val = (b i).val.val) →
      Nonempty (SpinTorus D b) := by
  letI := H.simple
  intro P h E hE D b C a U hr ι he
  cases isEmpty_or_nonempty I with
  | inl h₀ =>
    letI := h₀
    let Y (i : I) := (2 : ℂ) • Q.compactTangentEquiv (b i)
    obtain ⟨s,hs⟩ := torus_of_integral_coordinates (H := H) h E Y C (fun i ↦ a (ι i))
      (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i)
    exact ⟨⟨s,Bialgebra.counitAlgHom ℂ _,fun i ↦ isEmptyElim i,hs⟩⟩
  | inr hn =>
    obtain ⟨o⟩ := hn
    refine spin_torus_of_integral_coordinates (H := H) (Q := Q) h E hE D b o
      C (fun i ↦ a (ι i)) he ?_ ?_
    · intro i hi
      exact (integral_orthogonal_pair C U a.dualBasis hr a a.dualBasis_apply_self
        (ι.injective.ne hi)).1
    · exact integral_orthogonal_twice C U a.dualBasis hr a a.dualBasis_apply_self (ι o)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
