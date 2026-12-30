import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.PointRepresentation

/-! Compact equivalence on points, preserving the original evaluation. -/
noncomputable section
open TauCeti.Comodule WithConv
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open RationalComodule SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (ψ : PairCharacter N.parabolicData.parabolicPair)
local notation "X" => (N.parameterFunctor χ hP).obj Z
local notation "Y" => (N.parameterFunctor ψ hP).obj Z

theorem exists_parameterPointEquiv_of_fixed_fibre {K : Type} [Group K]
    (p : K →* WithConv (A →ₐ[ℂ] ℂ)) (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (h : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP χ Z d))
    (h' : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP ψ Z d)) :
    ∃ e : Representation.Equiv ((pointRepresentation (X).coaction).comp p)
      ((pointRepresentation (Y).coaction).comp p),
      ∀ x, N.parameterEvaluation hP ψ Z (e x) = N.parameterEvaluation hP χ Z x := by
  letI := (X).coaction
  letI := (Y).coaction
  obtain ⟨j, hj, he⟩ := N.exists_parameterCompactEquiv_of_fixed_fibre hP χ Z ψ hχ hψ h h'
  let f : Representation.IntertwiningMap ((pointRepresentation (X).coaction).comp p)
      ((pointRepresentation (Y).coaction).comp p) :=
    ⟨j.toLinearMap, fun k ↦ LinearMap.ext fun v ↦
      (atPoint_natural (p k).ofConv j.toLinearMap j.map_coact v).symm⟩
  exact ⟨f.ofBijective hj, he⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
