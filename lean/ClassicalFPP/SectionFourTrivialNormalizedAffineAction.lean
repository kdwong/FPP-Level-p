import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.PairTensor
import ClassicalFPP.SeparatingPointRestriction

noncomputable section

set_option quotPrecheck false

open WithConv Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem affineAction_of_transport
    {XType : Type*} {V : ℂ → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (F : ∀ v, V 0 ≃ₗ[ℂ] V v)
    (A : ∀ v, XType → Module.End ℂ (V v))
    (Γ : ℂ → XType → Module.End ℂ (V 0))
    (hΓ : ∀ v X x, Γ v X x = (F v).symm (A v X (F v x)))
    (hbase : ∀ x, F 0 x = x)
    (Δ : XType → Module.End ℂ (V 0))
    (ha : ∀ v X x, Γ v X x = Γ 0 X x + v • Δ X x)
    (v : ℂ) (X : XType) (x : V 0) :
    A v X (F v x) = F v (A 0 X x + v • Δ X x) := by
  have hact (t : ℂ) (Y : XType) (y : V 0) :
      A t Y (F t y) = F t (Γ t Y y) := by
    rw [hΓ, LinearEquiv.apply_symm_apply]
  have hzero (Y : XType) (y : V 0) : Γ 0 Y y = A 0 Y y := by
    simpa only [hbase] using (hact 0 Y y).symm
  rw [hact, ha, hzero]

/-- An evaluation-preserving compact identification with affine Lie action. -/
abbrev HasAffineAlgebraicAction
    {A g W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates A g} [P.Presentation]
    (S : Representations.{0} P) (Y : ℂ → Representations.{0} P)
    (ε₀ : S.V →ₗ[ℂ] W) (ε : ∀ v, (Y v).V →ₗ[ℂ] W)
    (ζ : Module.Dual ℂ g) : Prop :=
  let ρ := pointRepresentation S.coaction
  ∃ (F : ∀ v : ℂ, S.V ≃ₗ[ℂ] (Y v).V) (Δ : g →ₗ[ℂ] Module.End ℂ S.V),
    (∀ v, (Y v).coact.comp (F v).toLinearMap =
      ((F v).toLinearMap.rTensor A).comp S.coact) ∧
    (∀ v x, ε v (F v x) = ε₀ x) ∧
    (∀ v X x, (Y v).action X (F v x) = F v (S.action X x + v • Δ X x)) ∧
    (∀ k : WithConv (A →ₐ[ℂ] ℂ), ∀ X x,
      ρ k (Δ X x) = Δ (atPoint k.ofConv P.adjoint X) (ρ k x)) ∧
    (∀ X x, ε₀ (Δ X x) = ζ X • ε₀ x)

section NormalizedAffine

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{0} L) (ψ : ℂ → PairCharacter N.parabolicData.parabolicPair)

local notation:max "Standard" v:arg => ((N.parameterFunctor (ψ v) hP).obj Z)
local notation:max "Evaluate" v:arg => (N.parameterEvaluation hP (ψ v) Z)

/-- In the common compact realization, the linearly varying inducing differential
gives the affine Lie action and its evaluated linear term. -/
theorem affineAction_of_normalizedEvaluation
    (F : ∀ v, (Standard 0).V ≃ₗ[ℂ] (Standard v).V)
    (hco : ∀ v, (F v).toLinearMap.rTensor A ∘ₗ (Standard 0).coact =
      (Standard v).coact ∘ₗ (F v).toLinearMap)
    (heval : ∀ v x, (Evaluate v) (F v x) = (Evaluate 0) x)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hA : AlgebraicPointsSeparate A) (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ (P.inclusion D) = 0)
    (hψ : ∀ v (X : N.parabolicData.parabolic), (ψ v).differential X - (ψ 0).differential X = v * ζ X.val) :
    HasAffineAlgebraicAction (Standard 0) (fun v ↦ Standard v)
      (Evaluate 0) (fun v ↦ Evaluate v) ζ := by
  let points : WithConv (A →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ) := MonoidHom.id _
  have hpoints : SeparatingPointFamily fun k ↦ (points k).ofConv :=
    fun a b h ↦ hA a b (fun p ↦ h (toConv p))
  let Γ (v : ℂ) : g →ₗ[ℂ] Module.End ℂ (Standard 0).V :=
    (N.parameterTransportedAction hP Z ψ F v).toLinearMap
  let Δ := Γ 1 - Γ 0
  have hF₀ (x : (Standard 0).V) : F 0 x = x := by
    letI := (Standard 0).coaction
    let idC : Hom ℂ A (Standard 0).V (Standard 0).V := Hom.id ℂ A (Standard 0).V
    exact N.parameterTransportedAction_matches_compactMap hP Z hspan ψ F hco heval
      (Standard 0).coaction 0 idC idC (fun _ ↦ rfl) x
  refine ⟨F, Δ, fun v ↦ (hco v).symm, heval, ?_, ?_, ?_⟩
  · intro v X x
    have ha (u : ℂ) (Y : g) (z : (Standard 0).V) :
        Γ u Y z = Γ 0 Y z + u • Δ Y z :=
      N.parameterTransportedAction_affine hP Z hspan points hpoints ψ F hco heval ζ hζ hψ u Y z
    exact affineAction_of_transport F (fun u Y ↦ (Standard u).action Y)
      (fun u Y ↦ Γ u Y) (fun _ _ _ ↦ rfl) hF₀ (fun Y ↦ Δ Y) ha v X x
  · intro k X x
    exact N.parameterMovingAction_covariant hP Z points ψ F hco k X x
  · intro X x
    have h := N.parameterTransportedAction_evaluation hP Z hspan ψ F hco heval ζ hζ hψ 1 X x
    change (Evaluate 0) (Δ X x) = (1 * ζ X) • (Evaluate 0) x at h
    simpa only [one_mul] using h

end NormalizedAffine

end ClassicalFPP.SectionFour
