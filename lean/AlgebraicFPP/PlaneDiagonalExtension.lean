import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalStage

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
local notation "ρ" => pointRepresentation Z.coaction
local notation "σ" => pointRepresentation (S).coaction
local notation "τ₁" => pointRepresentation (Y).coaction
local notation "W" => U₀.W

variable {r : WithConv (B →ₐ[ℂ] ℂ)} (R : Reflection φ r)
    (T : Orientation φ (pointRepresentation Z.coaction))
    (U : Orientation ψ (pointRepresentation ((N.parameterFunctor (zeroTwist N) hb).obj Z).coaction))
    (he : Preserves U.op T.op (N.parameterEvaluation hb (zeroTwist N) Z))

include R he hN hF in
theorem extension_to_positive :
    ∃ f : (Y).V →ₗ[ℂ] (S).V ⊗[ℂ] (W), Function.Injective f ∧
      (∀ y, (ev).rTensor (W) (f y) = U₀.i ((ev₀) y)) ∧
      ∀ c : G D₀.R.C, ∀ y, f ((τ₁) ((pt D₀.R.b) c) y) =
        ((σ) ((pt D₀.R.w) c)).rTensor (W) (f y) := by
  have hk : SeparatingPointFamily fun k : G B ↦ k.ofConv :=
    fun a b hab ↦ hM.separates a b (fun p ↦ hab (WithConv.toConv p))
  have hl : SeparatingPointFamily fun k : G A ↦ k.ofConv :=
    fun a b hab ↦ hP.separates a b (fun p ↦ hab (WithConv.toConv p))
  have hv : SeparatingPointFamily fun k : G E ↦ k.ofConv :=
    fun a b hab ↦ hQ.separates a b (fun p ↦ hab (WithConv.toConv p))
  obtain ⟨d,hd,res⟩ := D₀.R.split
  have hT := positive_test N hb (zeroTwist N) Z rfl hN (I B) hk (I A) (j₀)
    (fun _ ↦ rfl) ψ (fun h ↦ (τ₁) (d h)) D₀.R.w D₀.R.surj D₀.R.points D₀.R.red
    (corestrictRationalComodule D₀.R.b.toCoalgHom (Y).coaction) (by
      intro h hh
      obtain ⟨z,hz,hz'⟩ := res h hh
      exact ⟨z,hz,fun x ↦ by rw [pairCoordinate_corestrict_atPoint,hz'];rfl⟩)
  have hn : ∀ y, (∀ t, ψ t = 1 → (ev₀) ((τ₁) (d t) y) = 0) → y = 0 :=
    positive_cut (H := G A) (J := G E) (C := G D) (K := G B) R (a₀) (j₀) D₀.p d D₀.sign (fun t ht ↦ (hd t ht).1) D₀.pull
      (τ₁) (pointRepresentation X.coaction) (ev₀)
      (evaluation_on_points F hc (zeroTwist F) X rfl (I D) (I E) (a₀) (fun _ ↦ rfl))
      (F.parameterEvaluation_separating_compact_translates hc X hF.1 (I E) hv (zeroTwist F))
  have hg (k : G B) (hk' : φ k = 1) (y) :
      U₀.i ((ev₀) ((τ₁) (d ((j₀) k)) y)) = ((ρ) k).rTensor (W) (U₀.i ((ev₀) y)) := by
    obtain ⟨c,hc',hi⟩ := D₀.test_map Z X U₀ d hd k hk'
    rw [← hc']
    exact (congrArg U₀.i (F.parameterEvaluation_atPoint hc (zeroTwist F) X rfl c.ofConv y).symm).trans (hi _)
  obtain ⟨f,hf,ef,h⟩ := positive_embedding (J := G E) (K := G B) (H := G A) (g := U₀.i.comp (ev₀)) (τ := τ₁) (u := d)
    R T U he D₀.sign (evaluation_on_points N hb (zeroTwist N) Z rfl (I B) (I A) (j₀) (fun _ ↦ rfl))
    (N.parameterEvaluation_separating_compact_translates hb Z hN.1 (I A) hl (zeroTwist N))
    hg (fun y hy ↦ hn y (fun t ht ↦ U₀.inj ((hy t ht).trans (map_zero _).symm)))
    (D₀.R.mul d hd) hT
  refine ⟨f,hf,ef,fun c y ↦ ?_⟩
  have ht : ψ ((pt D₀.R.w) c) = 1 := (D₀.R.ker _).mp ⟨c.ofConv,rfl⟩
  have hx := hd _ ht
  have hy := D₀.R.sect c
  rw [D₀.R.inject (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)]
  exact h _ ht y

#print axioms extension_to_positive
end DiagonalStage
end ParityTensor
end ClassicalFPP.SectionSeven
