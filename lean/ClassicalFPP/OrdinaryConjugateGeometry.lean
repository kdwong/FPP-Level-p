import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryFlagGeometry
import AlgebraicFPP.OrdinarySplitMatching

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
universe u

variable {A₀ B O T g₀ : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {α : Module.Dual ℂ D.h} {G : CartanGeometry Q D C α}

local notation "g" => ℂ ⊗[ℝ] g₀
variable (J : InductionGeometry G O T)
namespace OrdinaryFlagConjugacy

variable {J} (F : OrdinaryFlagConjugacy J)

local notation "outer" => J.data.outer
local notation "inner" => J.data.inner
local notation "d₀" => J.data.outer.parabolicData.parabolic
local notation "p₀" => J.data.inner.parabolicData.parabolic
local notation "d₁" => nonnegativeRootSubalgebra G.cartan (F.onCartan J.ordinaryGrading)
local notation "p₁" => LieSubalgebra.comap Q.l.incl d₁

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 165000 in
private theorem ordinaryIso
    (Z : Representations.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hk : Commute (toConv ((Algebra.ofId ℂ O).comp k.ofConv))
      (toConv (outer).parabolicData.compact.coordinate.toAlgHom))
    (ha : ∀ x : d₁, atPoint k.ofConv P.pairCoordinates.adjoint (x : g) = (F.outerChange x : g))
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hUZ : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor O).comp Z.coact)
    (hUL : ∀ x z, U (Z.action x z) = Z.action (F.inOrdinaryLevi x) (U z)) :
    Nonempty (J.data.ordinaryFrom Z ν ≅ F.comparison.ordinaryFrom Z (F.parameter ν)) := by
  exact (outer).matching_split_inductions d₁ F.outerChange F.ambient F.inOrdinaryLevi
    F.outerChange_val F.outer_compact.inclusion F.outer_compact.adjoint F.levi_inclusion F.levi_adjoint
    J.data.outerSplit F.onSplit ν Z U P.preservesBracket k
    hk ha hUZ hUL F.comparison.outer F.comparison.outerSplit (F.parameter ν) rfl HEq.rfl rfl

set_option maxHeartbeats 165000 in
private theorem innerPrincipalIso
    (γ : Representations.{u} J.cartanPair) (ν : Module.Dual ℂ G.splitSpace)
    (k : WithConv (B →ₐ[ℂ] ℂ))
    (hk : Commute (toConv ((Algebra.ofId ℂ T).comp k.ofConv))
      (toConv (inner).parabolicData.compact.coordinate.toAlgHom))
    (ha : ∀ x : p₁, atPoint k.ofConv Q.leviPair.adjoint (x : Q.l) = (F.innerChange x : Q.l))
    (hγ : OrdinaryInduction.IsFineAt γ (G.lambda - G.rhoU))
    (hγweight : ∀ x, (G.lambda - G.rhoU) (F.onCartan x) = (G.lambda - G.rhoU) x) :
    Nonempty (J.data.innerPrincipal γ ν ≅ F.comparison.innerPrincipal γ (F.parameter ν)) := by
  let U : γ.V ≃ₗ[ℂ] γ.V := LinearEquiv.refl ℂ γ.V
  have hcoact : γ.coact.comp U.toLinearMap = (U.toLinearMap.rTensor T).comp γ.coact := by
    simp [U]
  have hLie (x : G.cartan) (z : γ.V) : U (γ.action x z) = γ.action (F.onCartan x) (U z) := by
    change γ.action x z = γ.action (F.onCartan x) z
    exact (hγ.2.2 x z).trans ((congrArg (fun a : ℂ ↦ a • z) (hγweight x).symm).trans
      (hγ.2.2 (F.onCartan x) z).symm)
  exact (inner).matching_split_inductions p₁ F.innerChange F.inFineLevi F.onCartan
    F.innerChange_val F.inner_compact.inclusion F.inner_compact.adjoint F.cartan_inclusion F.cartan_adjoint
    J.data.innerSplit F.onSplit ν γ U Q.levi_preservesBracket k
    hk ha hcoact hLie F.comparison.inner F.comparison.innerSplit (F.parameter ν) rfl HEq.rfl rfl

private theorem quotientAlongIso {A m : Type u} [CommRing A] [Bialgebra ℂ A]
    [LieRing m] [LieAlgebra ℂ m] {K : GKCoordinates A m} [K.Presentation]
    {M N V : Representations.{u} K} (e : M ≅ N) (q : M ⟶ V)
    (hq : Function.Surjective (Representations.linearMap q)) :
    e.hom ≫ (e.inv ≫ q) = q ∧ Function.Surjective (Representations.linearMap (e.inv ≫ q)) := by
  refine ⟨by simp, ?_⟩
  have he : Function.Surjective (Representations.linearMap e.inv) := fun x ↦
    ⟨Representations.linearMap e.hom x, LinearMap.congr_fun (congrArg Representations.linearMap e.hom_inv_id) x⟩
  exact hq.comp he

/-- Both prescribed quotient maps transport through the normalized
induction isomorphisms for the same parameter. The identifications
commute with the two original quotient maps. -/
theorem transportPrescribedQuotients
    (Z : Representations.{u} J.leviPair) (γ : Representations.{u} J.cartanPair)
    (ν : Module.Dual ℂ G.splitSpace)
    {X : Representations.{u} P.pairCoordinates} {Y : Representations.{u} Q.leviPair}
    (q₀ : J.data.ordinaryFrom Z ν ⟶ X) (h₀ : Function.Surjective (Representations.linearMap q₀))
    (q₁ : J.data.innerPrincipal γ ν ⟶ Y) (h₁ : Function.Surjective (Representations.linearMap q₁))
    (k₀ : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (k₁ : WithConv (B →ₐ[ℂ] ℂ))
    (hk₀ : Commute (toConv ((Algebra.ofId ℂ O).comp k₀.ofConv))
      (toConv (outer).parabolicData.compact.coordinate.toAlgHom))
    (hk₁ : Commute (toConv ((Algebra.ofId ℂ T).comp k₁.ofConv))
      (toConv (inner).parabolicData.compact.coordinate.toAlgHom))
    (ha₀ : ∀ x : d₁, atPoint k₀.ofConv P.pairCoordinates.adjoint (x : g) = (F.outerChange x : g))
    (ha₁ : ∀ x : p₁, atPoint k₁.ofConv Q.leviPair.adjoint (x : Q.l) = (F.innerChange x : Q.l))
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hUZ : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor O).comp Z.coact)
    (hUL : ∀ x z, U (Z.action x z) = Z.action (F.inOrdinaryLevi x) (U z))
    (hγ : OrdinaryInduction.IsFineAt γ (G.lambda - G.rhoU))
    (hγweight : ∀ x, (G.lambda - G.rhoU) (F.onCartan x) = (G.lambda - G.rhoU) x) :
    ∃ (E₀ : J.data.ordinaryFrom Z ν ≅ F.comparison.ordinaryFrom Z (F.parameter ν))
      (E₁ : J.data.innerPrincipal γ ν ≅ F.comparison.innerPrincipal γ (F.parameter ν))
      (Q₀ : F.comparison.ordinaryFrom Z (F.parameter ν) ⟶ X)
      (Q₁ : F.comparison.innerPrincipal γ (F.parameter ν) ⟶ Y),
      E₀.hom ≫ Q₀ = q₀ ∧ E₁.hom ≫ Q₁ = q₁ ∧
        Function.Surjective (Representations.linearMap Q₀) ∧
        Function.Surjective (Representations.linearMap Q₁) := by
  obtain ⟨E₀⟩ := F.ordinaryIso Z ν k₀ hk₀ ha₀ U hUZ hUL
  obtain ⟨E₁⟩ := F.innerPrincipalIso γ ν k₁ hk₁ ha₁ hγ hγweight
  obtain ⟨hc₀, hs₀⟩ := quotientAlongIso E₀ q₀ h₀
  obtain ⟨hc₁, hs₁⟩ := quotientAlongIso E₁ q₁ h₁
  exact ⟨E₀, E₁, E₀.inv ≫ q₀, E₁.inv ≫ q₁, hc₀, hc₁, hs₀, hs₁⟩

end OrdinaryFlagConjugacy
end ClassicalFPP.OrdinaryInduction.SRV
