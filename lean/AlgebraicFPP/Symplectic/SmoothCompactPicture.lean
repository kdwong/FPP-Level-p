import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CompactSmoothBijective

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.CompactSections Langlands.RealCoveringGroups Representation WithConv
open scoped ContDiff Manifold

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]


/-- The compact picture of a normalized induced module. Its sections
are determined by evaluation on compact translates. -/
def HasSmoothCompactPicture (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    {C E H : Type*} [Group C] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀] [ChartedSpace H K₀]
    (I : ModelWithCorners ℝ E H) (i : C →* K₀)
    (ε : K₀ →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (η : C →* WithConv (B →ₐ[ℂ] ℂ)) : Prop :=
    let S := ((N.parameterFunctor χ P.preservesBracket).obj Z)
    let μ : Representation ℂ K₀ S.V := (pointRepresentation S.coaction).comp ε
    let σ : Representation ℂ C Z.V := (pointRepresentation Z.coaction).comp η
    let W := smoothLocallyFinitePart I (coind i σ)
    ∃ F : μ.IntertwiningMap W.toRepresentation, Function.Bijective F ∧
      ∀ x k, (F x).val.val k = N.parameterEvaluation P.preservesBracket χ Z (μ k x)

theorem smooth_picture_of_tangent_span (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    {C E H : Type*} [Group C] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {K₀ : Type u} [Group K₀] [TopologicalSpace K₀] [ChartedSpace H K₀]
    (I : ModelWithCorners ℝ E H) (i : C →* K₀)
    (ε : K₀ →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (η : C →* WithConv (B →ₐ[ℂ] ℂ))
    (hcompat : ∀ k, (ε (i k)).ofConv =
      (η k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hη : SeparatingPointFamily fun k ↦ (η k).ofConv)
    (hsmooth : ∀ a : (ℂ ⊗[ℝ] A₀), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a))
    (hχ : (χ.value : B) = 1)
    (hrat : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K₀ V)
        (hV : Module.Finite ℂ V), IsSmoothFiniteRepresentation (I := I) hV ρ →
        ∃ d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V, (pointRepresentation d).comp ε = ρ) :
    P.HasSmoothCompactPicture M N χ Z I i ε η :=
  P.smooth_compact_bijective M N hA hspan hinter χ Z I i ε η
    hcompat hε hη hsmooth hχ hrat

end ClassicalFPP.CartanPair
