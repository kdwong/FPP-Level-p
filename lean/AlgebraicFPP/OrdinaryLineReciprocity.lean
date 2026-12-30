import AlgebraicFPP.OrdinaryFibreReciprocity
import AlgebraicFPP.OrdinaryImageGroup
import ClassicalFPP.OrdinaryLineCharacter

noncomputable section

open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv LieAlgebra Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData


variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "D" => N.parabolicData.parabolic

local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "r₀" => N.parabolicData.compact.coordinate

/-- Evaluation on a spherical inducing line is invariant under the whole
compact inducing group, including its other connected components. -/
theorem compact_line_invariant
    (hχ : (χ.value : B) = 1)
    (hz : ∀ k v, Z.compactAction k v = v)
    (b : Z.V ≃ₗ[ℂ] ℂ)
    (m : R.K) (hm : m ∈ N.inducingCompact) (v : (((N.parameterFunctor χ hP).obj Z)).V) :
    b ((ε) ((((N.parameterFunctor χ hP).obj Z)).compactAction m v)) = b ((ε) v) := by
  obtain ⟨p,hp⟩ := (N.mem_inducingCompact m).mp hm
  rw [N.evaluate_compact_point hP Z χ hχ p m hp]
  obtain ⟨k,rfl⟩ := T.point_surjective p
  rw [← T.action_apply,Representations.action_coaction,hz]

/-- The compact adjunction for a spherical inducing line. -/
theorem unique_spherical_lift
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hχ : (χ.value : B) = 1)
    (hz : ∀ k v, Z.compactAction k v = v)
    (b : Z.V ≃ₗ[ℂ] ℂ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (ψ : Module.Dual ℂ V)
    (hψ : ∀ m ∈ N.inducingCompact, ∀ v, ψ (R.action c m v) = ψ v) :
    ∃! f : V →ₗ[ℂ] (((N.parameterFunctor χ hP).obj Z)).V, (∀ k v, f (R.action c k v) = (((N.parameterFunctor χ hP).obj Z)).compactAction k (f v)) ∧
      ∀ v, b ((ε) (f v)) = ψ v := by
  have ht := N.existsUnique_compact_map hP χ Z hspan hinter c (b.symm.toLinearMap.comp ψ)
    (by
      intro p k hk v
      have hm := (N.mem_inducingCompact k).mpr ⟨p,hk⟩
      change b.symm (ψ (R.action c k v)) = atPoint p (W).coaction (b.symm (ψ v))
      rw [hψ k hm, N.trivial_fibre_action χ Z hχ hz])
  obtain ⟨f,⟨hf,hv⟩,hu⟩ := ht
  refine ⟨f,⟨hf,fun v ↦ (congrArg b (hv v)).trans (b.apply_symm_apply (ψ v))⟩,?_⟩
  rintro j ⟨hj,he⟩
  apply hu j
  exact ⟨hj,fun v ↦ b.injective ((he v).trans (b.apply_symm_apply (ψ v)).symm)⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
