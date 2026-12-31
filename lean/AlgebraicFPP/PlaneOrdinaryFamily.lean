import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneConstituent

/-! The mixed family at the prescribed irreducible module. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 640000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory LieAlgebra OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A) [MeasurableSpace K.K] [BorelSpace K.K]
  {μ : CompactType A}

variable [PreconnectedSpace K.K] {B m : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing m] [LieAlgebra ℂ m] {M : GKCoordinates B m} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (ν ξ : Dual ℂ a)
  {X : HC.{0} ρ.pair}

local notation "obj" => ABPTV.inCoordinates (P := P.pairCoordinates) ρ
local notation "ray₀" => ordinaryRay N Z (splitLine N S ν ξ)
local notation "p" => N.parabolicData.parabolic
local notation "ζₜ" t:max => splitLine N S ν ξ ((t : Ray).val : ℂ)

/-- At the origin the selected module is exactly the supplied module.
The evaluation on the common compact space is the one identifying all
the ordinary inductions with this space. -/
theorem ordinary_family_of_admissible
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (ζ : Dual ℂ (ℂ ⊗[ℝ] g)) (hr : ∀ x, ζ (complexificationConjugation g x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hZ : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (W : InducingWeight N Z S ν ξ)
    (hs : Simple X) (hsub : Representations.IsSubquotient (obj X) ((ray₀) origin))
    (ho : μ.Occurs (obj X).coaction) :
    ∃ (J : Ray → HC.{0} ρ.pair) (F : Family P K.complexPoints (ray₀) (fun t ↦ obj (J t)) μ),
      J origin = X ∧ F.action.ζ = ζ ∧ ∃ e : F.action.F ≃ₗ[ℂ] Z.V,
        ∀ (t : Ray) (v : ((ray₀) origin).V),
          e (F.action.ev v) = N.parameterEvaluation P.preservesBracket (ζₜ t) Z (F.action.E t v) := by
  obtain ⟨C,hC,e,he⟩ := ordinary_compact_action N Z K.complexPoints hP K.separating
    hspan hinter (splitLine N S ν ξ) (fun t ↦ S.compact_trivial _) ζ hr hk (by
      intro t x
      simp only [splitLine,S.differential,hζ,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul, zero_mul,add_zero,add_sub_cancel_left])
  have hA := P.allParameterEvaluations_of_relative M N N.parabolicData rfl
    ρ.separates hspan hinter
  have hfin (t : Ray) : FiniteTypeMultiplicities ((ray₀) t).coaction :=
    P.ordinaryMember_admissible M N (ζₜ t) Z hA (S.compact_trivial _) hf
  obtain ⟨J,F,hJ,hF⟩ := selected_family K hP C h24 hfin hs hsub ho W.C
    (fun t U hu ↦ InducingWeight.real_character N Z K.complexPoints S ν ξ K.separating
      K.regular hZ hproj hspan W t hu)
  refine ⟨J,F,hJ,?_,?_⟩
  · rw [hF]
    exact hC
  · rw [hF]
    exact ⟨e,he⟩

#print axioms ordinary_family_of_admissible
end ClassicalFPP.SectionSeven
