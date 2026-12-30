import AlgebraicFPP.OrdinaryCompactIdentification
import SharedGK.Modules.Basic
import ClassicalFPP.ParameterCompactIdentifications
import ClassicalFPP.OrdinaryCompactFixedFibre

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


open TauCeti.Comodule
local notation "A" => ℂ ⊗[ℝ] A₀

/-- Evaluation determines the compact realization uniquely across all
characters with trivial restriction to the compact subgroup. -/
theorem compact_equivalences {ι : Type*}
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (Z : Representations.{u} M) (χ : ι → PairCharacter N.parabolicData.parabolicPair)
    (hχ : ∀ ν, ((χ ν).value : B) = 1) (ν₀ : ι) :
    P.CompactIdentification M N Z χ ν₀ := by
  unfold CompactIdentification OrdinaryInduction.NormalizedData.CompactAt
  intro X e
  have hb (ν : ι) : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom P.preservesBracket (χ ν) Z d) := by
    intro U _ _ d
    exact P.ordinaryParameterEvaluation_bijective M N hA hspan hinter (χ ν) Z d
  letI := (X ν₀).coaction
  have hm (ν : ι) :
      letI := (X ν).coaction
      ∃ f : Hom ℂ A (X ν₀).V (X ν).V, Function.Bijective f ∧
        ∀ x, e ν (f x) = e ν₀ x :=
    N.exists_parameterCompactEquiv_of_fixed_fibre P.preservesBracket (χ ν₀) Z (χ ν)
      (hχ ν₀) (hχ ν) (hb ν₀) (hb ν)
  choose f hf he using hm
  let E (ν : ι) : (X ν₀).V ≃ₗ[ℂ] (X ν).V := by
    letI := (X ν).coaction
    exact LinearEquiv.ofBijective (f ν).toLinearMap (hf ν)
  refine ⟨E,?_,?_,?_⟩
  · intro ν
    letI := (X ν).coaction
    exact (f ν).map_coact
  · intro ν
    exact LinearMap.ext (he ν)
  · intro ν F hF heF
    letI := (X ν).coaction
    letI : TauCeti.Comodule ℂ B (X ν₀).V :=
      Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    letI := Z.coaction
    obtain ⟨T,hT⟩ := P.parameter_evaluation_equiv_at M N hA hspan hinter Z (χ ν) (hχ ν)
      (X ν₀).coaction
    let g : Hom ℂ A (X ν₀).V (X ν).V := ⟨F,hF⟩
    have eq : g = f ν := by
      apply T.injective
      apply Hom.toLinearMap_injective
      apply LinearMap.ext
      intro x
      change T g x = T (f ν) x
      rw [hT,hT]
      exact (LinearMap.congr_fun heF x).trans (he ν x).symm
    exact congrArg (fun k : Hom ℂ A (X ν₀).V (X ν).V ↦ k.toLinearMap) eq

end ClassicalFPP.CartanPair
