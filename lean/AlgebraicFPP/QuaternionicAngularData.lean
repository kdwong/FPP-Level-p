import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicInducingSpectrum
import AlgebraicFPP.VoganFactorTransfer
import AlgebraicFPP.QuaternionicLowestPartition
import AlgebraicFPP.Main

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix SectionNine

open SectionSeven SectionEight SectionNine.TypeC
open Langlands.HarishChandra CategoryTheory RationalComodule

/-- The angular inducing spectrum and the comparisons of negative
indices for the quaternionic general linear group in §9.2.
The central scalar is suppressed on restriction to the derived algebra. -/
def QuaternionicAngularData : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {n : ℕ} [NeZero n]
    {B₁ : Type} [CommRing B₁] [HopfAlgebra ℝ B₁]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B₁)]
    (P : CartanPair B₁ g) (K : CompactRealization B₁)
    (hP : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] B₁, x*x = x → x = 0 ∨ x = 1),
    letI := ambientPresentation P K.linearlyReductive
    ∀ (D : CompactWeightData P) (C : TypeC.Matrices D n)
      (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B₁) ((Fin n ⊕ Fin n) → ℂ)),
      (letI := c
       ∀ t, (C.phi (P.inclusion t)).toLin' = lieAction ((Fin n ⊕ Fin n) → ℂ) t) →
      (∀ y : P.k, C.phi (complexificationConjugation g y.val) = -(C.phi y.val)ᴴ) →
      ∀ hD : D.HasKillingNorm,
      ∀ (X : HC.{0} (ambient P K.linearlyReductive)) (hX : Simple X)
        (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (ambientPresentation P K.linearlyReductive) X H →
      ∀ (η : C.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood K.linearlyReductive X →
      ∀ (δ : CompactType B₁) (μ : Fin n → ℕ) (hm : Antitone μ)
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
              VoganFactorTransfer (ambientPresentation P K.linearlyReductive) X G σ ((quaternionicLists hu).data.factor k)

end ClassicalFPP.ABPTV
