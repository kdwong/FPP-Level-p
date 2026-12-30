import AlgebraicFPP.VoganIndexInequality
import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicInducingChoice
import AlgebraicFPP.QuaternionicLowestPartition
import AlgebraicFPP.QuaternionicSelectedSpectrum
import ClassicalFPP.SectionNineQuaternionicForms

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (hD : D.HasKillingNorm)
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
    (hP : P.AdjointDefinedOverReal)
    (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)

local notation "R₀" => ambientPresentation P ha

/-- The quaternionic case of Theorem 1.1 from the good-range
irreducibility theorem and the indicated two conclusions of the general
linear classification and signature transfer. The exponents and the
multiplicity comparisons refer to the same selected module. -/
theorem firstLevel_of_spectral_transfer (hi : GoodRangeSimple (P := P) ha)
    (hv : letI := ambientPresentation P ha
      ∀ (X : HC.{0} (ambient P ha)) (hX : Simple X)
        (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (R₀) X H →
      ∀ (η : C.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood ha X →
      ∀ (δ : CompactType A₀) (μ : Fin n → ℕ) (hm : Antitone μ)
        (hδ : D.IsLowest (inCoordinates (P := P.pairCoordinates) (R₀) X).coaction δ)
        (hμ : D.IsHighestWeight δ (weight C.q (row μ))),
      ∃ u, ∃ hu : SymmetricExponents μ u,
        C.HasInducingSpectrum hD hm ha K hP hk X u ∧
        ∀ G : (inCoordinates (P := P.pairCoordinates) (R₀) X).InvariantHermitianForm
            (P.pairCoordinatesConjugation hP),
          G.toForm.Nondegenerate →
          (∃ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) (R₀) X).coaction,
            0 < (G.toForm v v).re) →
          ∀ k τ, Change μ ((quaternionicLists hu).data.factor k) τ →
            ∀ σ, D.IsHighestWeight σ (weight C.q (row τ)) →
              VoganFactorTransfer (R₀) X G σ ((quaternionicLists hu).data.factor k)) :
    FirstLevelAssertion ha D C.fullCartan := by
  letI := ambientPresentation P ha
  intro X H η hX hH hχ hno hout
  obtain ⟨δ,μ,hm,hδ,hμ⟩ := C.exists_lowest_partition (R := R₀) hD X hX
  obtain ⟨u,hu,hs₀,hv'⟩ := hv X hX H hH η hχ hno δ μ hm hδ hμ
  have hs := C.selected_spectrum_of_inducing hD hm ha K hP hk X hX hδ hμ η
    (ABPTV.theorem23 P) hχ hs₀
  obtain ⟨F,hF⟩ := C.realized_of_selected_spectrum hD hm ha K hP hk X hX hδ hμ η hχ hu hs
  have hl := (D.lowest_joint_iff (R := R₀)
    (inCoordinates (P := P.pairCoordinates) (R₀) X) δ).mpr hδ
  exact quaternionic_indefinite ha X F hX hi hF hno η hout hχ C K hP hk hm δ hμ hl
    (angular_order hu) H hH (fun G hn hp k τ hc σ hσ ↦
      (hv' G hn hp k τ hc σ hσ).comparison)

end Matrices
end TypeC
end ClassicalFPP.SectionNine
