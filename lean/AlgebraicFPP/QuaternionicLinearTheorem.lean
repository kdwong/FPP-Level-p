import AlgebraicFPP.VoganIndexInequality
import SharedGK.Modules.Basic
import AlgebraicFPP.LinearCoordinatesTheorem
import AlgebraicFPP.QuaternionicCompactCoordinates
import AlgebraicFPP.QuaternionicFirstLevel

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

open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G' : Type} [CommRing G'] [HopfAlgebra ℝ G']
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G')]

open Matrix CategoryTheory SectionSix SectionSeven SectionEight
open SectionNine.TypeC
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n : ℕ}
local notation "s" => SectionEight.opposite (n := n)
local notation "σ₀" => complexificationConjugation g
local notation "J₀" => Fin n ⊕ Fin n

/-- The quaternionic special linear case, with the spectral hypotheses
stated for the actual lowest type and inducing infinitesimal character. -/
theorem theorem11_quaternionic_linear (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ g)
    (P : CartanPair A g) (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n))
    (hθ : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
      -(TypeC.sign i * TypeC.sign j * M.φ X (s j) (s i)))
    (hr : ∀ X : P.k, M.φ (σ₀ X.val) = -(M.φ X.val)ᴴ)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J₀ → ℂ))
    (hd : letI := c
          ∀ D, (M.φ (P.inclusion D)).toLin' = lieAction (J₀ → ℂ) D)
    (hi : GoodRangeSimple (P := P) K.linearlyReductive)
    (hv : letI := ambientPresentation P K.linearlyReductive
      ∀ (D : CompactWeightData P) (C : TypeC.Matrices D n),
      C.phi = M.φ → ∀ hD : D.HasKillingNorm,
      ∀ (X : HC.{0} (ambient P K.linearlyReductive)) (hX : Simple X)
        (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (ambientPresentation P K.linearlyReductive) X H →
      ∀ (η : C.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood K.linearlyReductive X →
      ∀ (δ : CompactType A) (μ : Fin n → ℕ) (hm : Antitone μ)
        (hδ : D.IsLowest (inCoordinates (P := P.pairCoordinates) (ambientPresentation P K.linearlyReductive) X).coaction δ)
        (hμ : D.IsHighestWeight δ (weight C.q (row μ))),
      ∃ u, ∃ hu : SymmetricExponents μ u,
        C.HasInducingSpectrum hD hm K.linearlyReductive K hP hk X u ∧
        ∀ G : (inCoordinates (P := P.pairCoordinates) (ambientPresentation P K.linearlyReductive) X).InvariantHermitianForm
            (P.pairCoordinatesConjugation hP),
          G.toForm.Nondegenerate →
          (∃ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) (ambientPresentation P K.linearlyReductive) X).coaction,
            0 < (G.toForm v v).re) →
          ∀ k τ, Change μ ((quaternionicLists hu).data.factor k) τ →
            ∀ σ, D.IsHighestWeight σ (weight C.q (row τ)) →
              VoganFactorTransfer (ambientPresentation P K.linearlyReductive) X G σ ((quaternionicLists hu).data.factor k)) :
    Theorem11 G' H' := by
  letI := ambientPresentation P K.linearlyReductive
  obtain ⟨D,C,hD,hC⟩ := TypeC.compact_weights P M hθ hr K.algebraicPoints hk
  exact theorem11_of_linear_coordinates H' e P K hP hk M c hd D C.fullCartan hD
    (C.firstLevel_of_spectral_transfer hD K.linearlyReductive K hP hk hi (hv D C hC hD))

end InvariantDifferentials
end ABPTV
end ClassicalFPP
