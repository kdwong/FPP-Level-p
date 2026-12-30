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

theorem central_value_at_identity {g V U : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (p : LieSubalgebra ℂ g) (d : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (a : g →ₗ⁅ℂ⁆ Module.End ℂ U) (E : U →ₗ[ℂ] V)
    (hE : ∀ x : p, ∀ w : U, E (a x.val w) = d x (E w))
    (C : PositiveCartan g) (hh : C.h ≤ p)
    (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (lam : Module.Dual ℂ C.h) (f : Module.Dual ℂ V)
    (hw : ∀ x : C.h, ∀ v,
      f (d (LieSubalgebra.inclusion hh x) v) = (lam + C.rho) x * f v)
    (hz : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      f (d (LieSubalgebra.inclusion hn x) v) = 0)
    (z : C.Center) (v : U) :
    f (E (UniversalEnvelopingAlgebra.lift ℂ a z.val v)) =
      C.centralCharacter lam z * f (E v) := by
  let F := EnvelopingCoinduction.lift p d a E hE
  have h := EnvelopingCoinduction.central_coefficient_of_cartan_functional
    p d C hh hn lam f hw hz (F v) 1 z
  have hv := EnvelopingCoinduction.lift_apply p d a E
    hE v
  simp only [one_mul] at h
  refine (congrArg f (hv z.val).symm).trans (h.trans ?_)
  have h₁ : UniversalEnvelopingAlgebra.lift ℂ a 1 v = v :=
    (LinearMap.congr_fun (map_one (UniversalEnvelopingAlgebra.lift ℂ a)) v).trans
      (Module.End.one_apply _)
  exact congrArg (fun y ↦ C.centralCharacter lam z * f y)
    ((hv 1).trans (congrArg E h₁))

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Group K] [TopologicalSpace K] [PreconnectedSpace K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

theorem character_of_separating_coefficient
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ x, Continuous fun k ↦ (κ k).ofConv x)
    (X : Representations.{0} P.pairCoordinates) (f : Module.Dual ℂ X.V)
    (hzero : ∀ j : X ⟶ X, (∀ v, f (Representations.linearMap j v) = 0) →
      Representations.linearMap j = 0)
    (C : PositiveCartan (ℂ ⊗[ℝ] g₀)) (lam : Module.Dual ℂ C.h)
    (he : ∀ (z : C.Center) (v : X.V),
      f (UniversalEnvelopingAlgebra.lift ℂ X.action z.val v) =
        C.centralCharacter lam z * f v) :
    HasInfinitesimalCharacter X.action (C.centralCharacter lam) := by
  intro z v
  let a : C.Center := z - algebraMap ℂ _ (C.centralCharacter lam z)
  let j := Representations.envelopingCentralMap (P := P.pairCoordinates) P.preservesBracket a
    (connected_center_fixed κ hsep hc P a) X
  have ha : C.centralCharacter lam a = 0 := by
    rw [show a = _ - _ from rfl, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hj (w) : f (Representations.linearMap j w) = 0 := by
    exact (he a w).trans (by rw [ha, zero_mul])
  have h := LinearMap.congr_fun
    (hzero j hj) v
  change UniversalEnvelopingAlgebra.lift ℂ X.action
    (z.val - algebraMap ℂ _ (C.centralCharacter lam z)) v = 0 at h
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h
  exact h

end ClassicalFPP.SectionSix
