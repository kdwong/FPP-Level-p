import SharedGK.HermitianForms.Hermitian
import ClassicalFPP.OrdinaryCompactEvaluation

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

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {V : Type u} [AddCommGroup V] [Module ℂ V]

local notation "D" => N.parabolicData.parabolic

local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "r₀" => N.parabolicData.compact.coordinate

/-- The compact inducing group, viewed as a subgroup of the original
group of algebraic points. -/
def inducingCompact : Subgroup R.K :=
  (R.pointsEquiv.symm.toMonoidHom.comp
    (pointPullback (F := ℂ) (r₀))).range

theorem mem_inducingCompact (k : R.K) :
    k ∈ N.inducingCompact ↔ ∃ p : B →ₐ[ℂ] ℂ, R.point k = p.comp (r₀).toAlgHom := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.ofConv, congrArg WithConv.ofConv
      (R.pointsEquiv.apply_symm_apply (pointPullback (F := ℂ) (r₀) p))⟩
  · rintro ⟨p,hp⟩
    refine ⟨toConv p, R.pointsEquiv.injective ?_⟩
    change R.pointsEquiv (R.pointsEquiv.symm (pointPullback (F := ℂ) (r₀) (toConv p))) =
      R.pointsEquiv k
    rw [R.pointsEquiv.apply_symm_apply]
    exact WithConv.ext hp.symm

theorem trivial_fibre_action (hχ : (χ.value : B) = 1)
    (hz : ∀ k v, Z.compactAction k v = v)
    (p : B →ₐ[ℂ] ℂ) (v : Z.V) :
    atPoint p (W).coaction v = v := by
  have he := N.parameterFibre_coaction_eq χ Z hχ
  obtain ⟨k,rfl⟩ := T.point_surjective p
  change atPoint (T.point k) (show TauCeti.Comodule ℂ B Z.V from (W).coaction) v = v
  rw [he,← T.action_apply,Representations.action_coaction]
  exact hz k v

end ClassicalFPP.OrdinaryInduction.NormalizedData
