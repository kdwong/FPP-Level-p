import SharedGK.Modules.Basic
import AlgebraicFPP.SpinTorusIntegralAxes
import AlgebraicFPP.IntegralOrthogonalAxes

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

open SectionSeven SectionSix

/-- For any orthogonal root system of rank at least two, the difference
and sum coroots give the compact spin torus on a linear group. -/
theorem spin_torus_of_orthogonal_roots [Nontrivial I] :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ (D : CompactWeightData P) (b : Module.Basis I ℂ D.h)
      (C : PositiveCartan 𝔤) (X : I → C.h) (E : Type)
      (e : Module.Basis I ℂ (Module.Dual ℂ C.h)),
    Set.range C.rootSystem.root = compactRowCoordinateRoots E e →
    (∀ i, (X i).val = (b i).val.val) →
    (∀ i j, e i (X j) = if j = i then 1 else 0) →
      Nonempty (SpinTorus D b) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D b C X E e hr he hv
  obtain ⟨o⟩ : Nonempty I := inferInstance
  exact spin_torus_of_integral_axes (H := H) h D b o C X he
    (fun _ hi ↦ (integral_orthogonal_pair C E e hr X hv hi).1)
    (integral_orthogonal_double C E e hr X hv o)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
