import ClassicalFPP.CartanHermitianCore
import SharedGK.Modules.Basic
import AlgebraicFPP.LaurentMatchingCoefficients
import AlgebraicFPP.AmbientTangentRestriction
import AlgebraicFPP.CompactTorusLattice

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

/-- On a linear group one may test the lattice of a maximal compact
torus in the representations of the full Lie algebra. -/
theorem compact_torus_of_integral_spectra :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ (D : CompactWeightData P) (b : I → D.h) (d : ℂ),
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V),
      Submodule.span ℂ (jointWeights (fun i ↦ ρ (d • (b i).val.val))) = ⊤) →
      ∃ s : (ℂ ⊗[ℝ] A) →ₐc[ℂ] DiagonalLaurentCoordinate I,
        ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) =
          d • P.compactTangentEquiv (b i) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D b d hs
  obtain ⟨r,hr,_,ht,_⟩ := h
  let Y := fun i ↦ d • P.compactTangentEquiv (b i)
  obtain ⟨s,he⟩ := restrict_to_torus (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r)
    (restriction_surjective r hr.1) Y (by
      intro V _ _ _ _
      let ρ := (lieAction (B := ℂ ⊗[ℝ] G) V).comp complex_tangent
      have hy (i : I) : P.inclusion (Y i) = d • (b i).val.val := by
        rw [show Y i = d • P.compactTangentEquiv (b i) from rfl,map_smul,
          P.compactTangentEquiv_inclusion]
      simp only [tangent_restriction P r ht,hy]
      exact hs V ρ)
  exact ⟨s,he⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
