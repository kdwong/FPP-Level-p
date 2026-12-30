import ClassicalFPP.SectionSixConnectedCenter
import ClassicalFPP.SectionSixFibreDetection
import ClassicalFPP.SectionSixDominantCharacter
import ClassicalFPP.OrdinaryCartanCoefficientCharacter

/-! The infinitesimal character from a single inducing coefficient. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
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
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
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

variable [TopologicalSpace K] [PreconnectedSpace K]

/-- A single nonzero Cartan eigenfunctional suffices, even for a
disconnected inducing group. The parameter includes the half-density.
Only the ambient compact group is required to be connected. -/
theorem ordinary_character_of_coefficient
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ x, Continuous fun k ↦ (κ k).ofConv x)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (C : PositiveCartan 𝔤) (hh : C.h ≤ p)
    (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (lam : Module.Dual ℂ C.h) (f : Module.Dual ℂ Z.V) (hf : f ≠ 0)
    (hw : ∀ x : C.h, ∀ v,
      f ((W).action (LieSubalgebra.inclusion hh x) v) = (lam + C.rho) x * f v)
    (hz : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      f ((W).action (LieSubalgebra.inclusion hn x) v) = 0) :
    HasInfinitesimalCharacter (X).action (C.centralCharacter lam) := by
  let F := EnvelopingCoinduction.lift (p) (W).action (X).action (E)
    (N.parameterEvaluation_intertwinesRestriction P.preservesBracket χ Z).1
  have he (z : C.Center) (v : (X).V) :
      f ((E) (UniversalEnvelopingAlgebra.lift ℂ (X).action z.val v)) =
        C.centralCharacter lam z * f ((E) v) := by
    have h := EnvelopingCoinduction.central_coefficient_of_cartan_functional
      (p) (W).action C hh hn lam f hw hz (F v) 1 z
    have hv := EnvelopingCoinduction.lift_apply (p) (W).action (X).action (E)
      (N.parameterEvaluation_intertwinesRestriction P.preservesBracket χ Z).1 v
    simp only [one_mul] at h
    refine (congrArg f (hv z.val).symm).trans (h.trans ?_)
    have h₁ : UniversalEnvelopingAlgebra.lift ℂ (X).action 1 v = v :=
      (LinearMap.congr_fun (map_one (UniversalEnvelopingAlgebra.lift ℂ (X).action)) v).trans
        (Module.End.one_apply _)
    exact congrArg (fun y ↦ C.centralCharacter lam z * f y)
      ((hv 1).trans (congrArg (E) h₁))
  intro z v
  let a : C.Center := z - algebraMap ℂ _ (C.centralCharacter lam z)
  let j := Representations.envelopingCentralMap (P := P.pairCoordinates) P.preservesBracket a
    (connected_center_fixed κ hsep hc P a) (X)
  have ha : C.centralCharacter lam a = 0 := by
    rw [show a = _ - _ from rfl, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hj (w) : f ((E) (Representations.linearMap j w)) = 0 := by
    exact (he a w).trans (by rw [ha, zero_mul])
  have h := LinearMap.congr_fun
    (endomorphism_zero_of_scalar_evaluation N Z χ hZ hproj hspan f hf j hj) v
  change UniversalEnvelopingAlgebra.lift ℂ (X).action
    (z.val - algebraMap ℂ _ (C.centralCharacter lam z)) v = 0 at h
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h
  exact h

end ClassicalFPP.SectionSix
