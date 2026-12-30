import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySplitData
import ClassicalFPP.OrdinaryCompactSmoothComparison
import ClassicalFPP.CartanOrdinaryReciprocity

/-! The compact realization of the line-only ordinary principal series. -/

noncomputable section

set_option maxErrors 1
set_option Elab.async false

open AlgebraicGeometry CategoryTheory Scheme Matrix WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Compact realization by smooth locally finite sections at every split parameter. -/
theorem exists_principalCompactSections
    {R B g₀ l : Type} [CommRing R] [HopfAlgebra ℝ R] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
    (P : CartanPair R g₀) [P.pairCoordinates.Presentation]
    {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
    {a : Type} [AddCommGroup a] [Module ℂ a] (D : OrdinaryInduction.SplitData N a)
    (r : (ℂ ⊗[ℝ] R) →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] R))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hd : Disjoint N.parabolicData.parabolic.toSubmodule P.k.toSubmodule)
    (Z : Representations.{0} L)
    {K₀ C E H : Type} [Group K₀] [Group C] [TopologicalSpace K₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H K₀]
    (I : ModelWithCorners ℝ E H) (i : C →* K₀)
    (ε : K₀ →* WithConv ((ℂ ⊗[ℝ] R) →ₐ[ℂ] ℂ)) (ηC : C →* WithConv (B →ₐ[ℂ] ℂ))
    (hcompat : ∀ k, (ε (i k)).ofConv =
      (ηC k).ofConv.comp r.toAlgHom)
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hη : SeparatingPointFamily fun k ↦ (ηC k).ofConv)
    (hsmooth : ∀ a : (ℂ ⊗[ℝ] R), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a))
    (hRat : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K₀ V)
      (hV : Module.Finite ℂ V), IsSmoothFiniteRepresentation (I := I) hV ρ →
      ∃ d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] R) V, (pointRepresentation d).comp ε = ρ)
    (ν : Module.Dual ℂ a) :
    let χ := D.character ν
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    let π : Representation ℂ K₀ S.V := (pointRepresentation S.coaction).comp ε
    let σ : Representation ℂ C Z.V := (pointRepresentation Z.coaction).comp ηC
    let W := smoothLocallyFinitePart I (coind i σ)
    ∃ e : Representation.Equiv π W.toRepresentation,
      ∀ x k, (e x).val.val k = N.parameterEvaluation P.preservesBracket χ Z (π k x) := by
  let χ := D.character ν
  have hχ := D.compact_trivial ν
  subst r
  have hinter (x : N.parabolicData.parabolic) (hx : x.val ∈ P.k) :
      x ∈ N.parabolicData.parabolicPair.inclusion.range := by
    exact ⟨0, (map_zero _).trans (Subtype.ext (Submodule.disjoint_def.mp hd x.val x.property hx)).symm⟩
  have hF (V : Type) [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] R) V) :=
    P.ordinaryParameterEvaluation_bijective L N hA hspan hinter χ Z d
  obtain ⟨f, hi, he, hs⟩ :=
    N.exists_parameterSmoothCompactComparison P.preservesBracket χ Z I i ε ηC hcompat hε hη hsmooth hχ hF
  exact ⟨f.ofBijective ⟨hi, hs hRat⟩, he⟩

end ClassicalFPP.SectionFour
