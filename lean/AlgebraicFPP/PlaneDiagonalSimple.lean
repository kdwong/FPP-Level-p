import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalExtension
import AlgebraicFPP.PlaneDiagonalEvaluation

/-! The simultaneous positive subgroup for one normalized induction in stages. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)

local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f
local notation "j₀" => pointPullback N.parabolicData.compact.coordinate
local notation "a₀" => pointPullback F.parabolicData.compact.coordinate
variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ} {ψ : WithConv (A →ₐ[ℂ] ℂ) →* ℤˣ}


namespace DiagonalStage
variable {N F} (D₀ : DiagonalStage N F φ ψ)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M) (X : Representations.{0} L)
    (hN : N.MeetsCompact) (hF : F.MeetsCompact)
    (U₀ : D₀.Coefficient Z X)

local notation "I" B:arg => MonoidHom.id (G B)
local notation "S" => (N.parameterFunctor (zeroTwist N) hb).obj Z
local notation "Y" => (F.parameterFunctor (zeroTwist F) hc).obj X
local notation "ev" => N.parameterEvaluation hb (zeroTwist N) Z
local notation "ev₀" => F.parameterEvaluation hc (zeroTwist F) X
local notation "ρ₁" => pointRepresentation Z.coaction
local notation "σ₁" => pointRepresentation (S).coaction
local notation "τ₁" => pointRepresentation (Y).coaction
local notation "W₁" => U₀.W

variable {r : WithConv (B →ₐ[ℂ] ℂ)} (R : Reflection φ r)
    (T : Orientation φ (pointRepresentation Z.coaction))
    (U : Orientation ψ (pointRepresentation ((N.parameterFunctor (zeroTwist N) hb).obj Z).coaction))
    (he : Preserves U.op T.op (N.parameterEvaluation hb (zeroTwist N) Z))

include he R hN hF U₀ in
theorem simple (ht : BothSigns T.op) (hU : Full U (S).action)
    (det : A) (hdet : ∀ h : G A, h.ofConv det = signValue (ψ h))
    (h₁ : Function.Surjective N.parabolicData.compact.coordinate)
    (h₂ : Function.Surjective F.parabolicData.compact.coordinate)
    (h₃ : Function.Surjective F.parabolicData.projection)
    (hX : X.IsIrreducible) : (Y).IsIrreducible := by
  obtain ⟨f,hf,ef,hh⟩ := D₀.extension_to_positive hb hc Z X hN hF U₀ R T U he
  have hv : SeparatingPointFamily fun k : G E ↦ k.ofConv :=
    fun a b hab ↦ hQ.separates a b (fun p ↦ hab (WithConv.toConv p))
  have hl : SeparatingPointFamily fun k : G A ↦ k.ofConv :=
    fun a b hab ↦ hP.separates a b (fun p ↦ hab (WithConv.toConv p))
  have hsep : ∀ y, (∀ c : G D₀.R.C, (ev) ((σ₁) ((pt D₀.R.w) c) y) = 0) → y = 0 := by
    intro y hy
    apply separates_positive (K := G B) (H := G A) (ρ := ρ₁) (σ := σ₁) R
      D₀.sign (evaluation_on_points N hb (zeroTwist N) Z rfl (I B) (I A) (j₀) (fun _ ↦ rfl))
      (N.parameterEvaluation_separating_compact_translates hb Z hN.1 (I A) hl (zeroTwist N))
    intro t ht
    obtain ⟨z,hz⟩ := (D₀.R.ker _).mpr ht
    rw [← show (pt D₀.R.w) (WithConv.toConv z) = t from WithConv.ext hz]
    exact hy _
  have hd := positive_differential D₀.R.w D₀.R.b D₀.R.points (S) (Y) D₀.u
    D₀.tangent D₀.adjoint (D₀.R.tangent hP.separates det hdet) f hh (ev)
    hsep hN.1 (fun z ↦ D₀.diagonal_evaluation hb hc Z X U₀ z f ef)
  let := hX.1
  let : Nontrivial (Y).V := Function.Surjective.nontrivial
    (evaluation_onto F hc (zeroTwist F) X rfl hF h₂)
  have hx := joint_of_irreducible (I D)
    (fun a b hab ↦ hL.separates a b (fun p ↦ hab (WithConv.toConv p))) X hX
  apply irreducible_of_joint (I E) hv
  refine positive_subgroup_simple (J := G E) (K := G B) (H := G A) (C := G D) (τ := τ₁) (π₀ := (Y).action) (e := ev₀)
    (i := U₀.i) hx ?_ ?_
    (F.parameterEvaluation_separating_compact_translates hc X hF.1 (I E) hv (zeroTwist F))
    hf ?_ (fun z ↦ ⟨D₀.u z,fun v ↦ (hd z v).symm⟩) hU ht (ev) he
      (evaluation_onto N hb (zeroTwist N) Z rfl hN h₁) ef
  · exact fun c ↦ ⟨(a₀) c,F.parameterEvaluation_atPoint hc (zeroTwist F) X rfl c.ofConv⟩
  · intro z
    obtain ⟨t,rfl⟩ := h₃ z
    exact ⟨t.val,_,fun v ↦ (eq_sub_iff_add_eq.mpr
      (F.parameterEvaluation_action hc (zeroTwist F) X t v).symm)⟩
  intro h hh'
  obtain ⟨z,hz⟩ := (D₀.R.ker _).mpr hh'
  rw [← show (pt D₀.R.w) (WithConv.toConv z) = h from WithConv.ext hz]
  exact ⟨_,fun v ↦ (hh (WithConv.toConv z) v).symm⟩

#print axioms simple
end DiagonalStage
end ParityTensor
end ClassicalFPP.SectionSeven
