import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratingCompactAxes
import AlgebraicFPP.IntegralWeightDecomposition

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
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

/-- Integrality of the compact axes on the ambient weight lattice
gives an algebraic torus with precisely the required tangent map. -/
theorem torus_on_integral_directions :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ (D : CompactWeightData P) (b : I → D.h) (d : ℂ)
      (C : PositiveCartan 𝔤) (X : I → C.h),
    (∀ i, (X i).val = d • (b i).val.val) →
    (∀ i, IntegralAxis C.h C.positiveElement (X i)) →
      ∃ s : (ℂ ⊗[ℝ] A) →ₐc[ℂ] DiagonalLaurentCoordinate I,
        ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) =
          d • P.compactTangentEquiv (b i) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D b d C X he hx
  apply compact_torus_of_integral_spectra (H := H) h D b d
  intro V _ _ _ ρ
  letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V ρ
  simp only [← he]
  exact integral_weights_span (V := V) C.h C.positiveElement X hx

/-- The case of a basis of the compact Cartan subalgebra. -/
theorem compact_torus_of_integral_axes :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ (D : CompactWeightData P) (b : Module.Basis I ℂ D.h) (d : ℂ)
      (C : PositiveCartan 𝔤) (X : I → C.h),
    (∀ i, (X i).val = d • (b i).val.val) →
    (∀ i, IntegralAxis C.h C.positiveElement (X i)) →
      Nonempty (CompactTorusMap D b d) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D b d C X he hx
  obtain ⟨s,hs⟩ := torus_on_integral_directions (H := H) h D b d C X he hx
  exact ⟨⟨s,hs⟩⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
