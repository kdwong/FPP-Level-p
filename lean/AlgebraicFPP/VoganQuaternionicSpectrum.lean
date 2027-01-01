import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicAngularCharacter
import AlgebraicFPP.VoganAngularTransfer

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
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


/-- The full Levi correspondence and its small types, for the extension
to the quaternionic general linear group trivial on the positive centre.
The form compared with the ambient form is on the full Levi. -/
def QuaternionicLeviTheorem : Prop :=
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
      ∃ u : Fin n → ℝ,
        C.HasInducingSpectrum hD hm K.linearlyReductive K hP hk X u ∧
        ∃ Y : FullLevi,
          Y.Factors (ambientPresentation P K.linearlyReductive) X δ
            (P.pairCoordinatesConjugation hP) μ quaternionicKind u
            (fun k σ ↦ D.IsHighestWeight σ (weight C.q (row (symplecticSmall μ k))))

theorem QuaternionicLeviTheorem.angular_characters (h : QuaternionicLeviTheorem)
    (dw : SphericalAdjointStatement) : QuaternionicAngularCharacters := by
  intro g _ _ _ _ _ n _ B₁ _ _ _ P K hP hk
  letI := ambientPresentation P K.linearlyReductive
  intro D C c hc hreal hD X hX H hH η hχ hno δ μ hm hδ hμ
  obtain ⟨u,hs,Y,hY⟩ := h P K hP hk D C c hc hreal hD X hX H hH η hχ hno δ μ hm hδ hμ
  exact ⟨u,hs,hY.quaternionic (ambientPresentation P K.linearlyReductive) Y X δ dw
    (fun v σ ↦ D.IsHighestWeight σ (weight C.q (row v)))⟩

#print axioms QuaternionicLeviTheorem.angular_characters
end ClassicalFPP.ABPTV
