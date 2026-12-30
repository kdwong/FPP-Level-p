import ClassicalFPP.SectionSixOrdinaryAction
import ClassicalFPP.SectionFourCharacterTwistTransport

/-! One scalar coefficient detects endomorphisms of a standard module. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open CategoryTheory OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection

variable (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "X" => ((N.parameterFunctor χ P.preservesBracket).obj Z)
local notation "E" => N.parameterEvaluation P.preservesBracket χ Z

/-- The normalized parabolic fibre remains irreducible after inflation
and both character twists. The split parameter is unrestricted. -/
theorem normalized_fibre_irreducible (hZ : Z.IsIrreducible)
    (hproj : Function.Surjective N.parabolicData.projection) :
    (W).IsIrreducible := by
  apply pairCharacterTwist_irreducible
  let Y := (Representations.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z
  apply pairCharacterTwist_irreducible N.halfDensity Y
  have hc : Y.coaction = Z.coaction :=
    Representations.restrictLieFunctor_coaction N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint Z
  change JointlySimple Y.coaction (Z.action.comp N.parabolicData.projection)
  rw [hc]
  refine ⟨hZ.1, fun U hU ↦ hZ.2 U ?_⟩
  intro y v hv
  obtain ⟨x, rfl⟩ := hproj y
  exact hU x v hv

/-- A nonzero endomorphism has full image after evaluation in the
irreducible fibre. Thus one nonzero functional on the fibre suffices
to test that an endomorphism vanishes. -/
theorem endomorphism_zero_of_scalar_evaluation
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (f : Module.Dual ℂ Z.V) (hf : f ≠ 0) (j : (X) ⟶ (X))
    (hj : ∀ v, f ((E) (Representations.linearMap j v)) = 0) :
    Representations.linearMap j = 0 := by
  let _ := (X).coaction
  let _ : TauCeti.Comodule ℂ B (X).V :=
    TauCeti.Comodule.Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let _ := (W).coaction
  let a := Representations.toComoduleHom (Representations.morphism_intertwines j)
  let b := N.parameterEvaluationCompactHom P.preservesBracket χ Z (X).coaction a
  have hb (x : p) (v : (X).V) : b ((X).action x.val v) = (W).action x (b v) := by
    have h : Representations.linearMap j ((X).action x.val v) =
        (X).action x.val (Representations.linearMap j v) := (Representations.morphism_intertwines j).1 _ _
    exact (congrArg (E) h).trans
      ((N.parameterEvaluation_intertwinesRestriction P.preservesBracket χ Z).1 x _)
  have hstable (x : p) (w) (hw : w ∈ b.range) : (W).action x w ∈ b.range := by
    obtain ⟨v, rfl⟩ := TauCeti.Comodule.Hom.mem_range.mp hw
    exact TauCeti.Comodule.Hom.mem_range.mpr ⟨_, hb x v⟩
  rcases (normalized_fibre_irreducible N Z χ hZ hproj).2 b.range hstable with h | h
  · have hr : P.pairCoordinates.inclusion.range = P.k := P.range_eq_fixed
    refine N.parameterEvaluation_compactMap_eq_zero P.preservesBracket χ Z
      (by rw [hr]; exact hspan) a ?_
    intro v
    have hv : b v ∈ b.range := TauCeti.Comodule.Hom.mem_range.mpr ⟨v, rfl⟩
    rw [h, TauCeti.Subcomodule.mem_bot] at hv
    exact hv
  · exfalso
    apply hf
    apply LinearMap.ext
    intro w
    let _ : TauCeti.Comodule ℂ B Z.V := (W).coaction
    have hw : w ∈ b.range := by rw [h]; exact TauCeti.Subcomodule.mem_top _
    obtain ⟨v, he⟩ := TauCeti.Comodule.Hom.mem_range.mp hw
    exact (congrArg f he.symm).trans (hj v)

end ClassicalFPP.SectionSix
