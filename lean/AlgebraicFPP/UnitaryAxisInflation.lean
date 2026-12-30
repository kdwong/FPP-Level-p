import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisMultiplicity
import AlgebraicFPP.UnitaryInflatedVector
import AlgebraicFPP.UnitaryLoweringCounit
import AlgebraicFPP.GradedEvaluationInjective

/-! Application of the angular line calculation to the coinduced coefficient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

private local instance : Q.parabolicPair.Presentation := Q.parabolicPairPresentation
private local instance : Q.leviPair.Presentation := Q.leviPairPresentation

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitarySection UnitaryBlockDatum UnitaryRows
local notation "J" => d.DefiniteAxis
open RationalCoinduction
variable [FiniteDimensional ℂ g]
  (Z : Representations.{0} Q.leviPair) (W : Representations.{0} Q.parabolicPair)
  (e : Z.V ≃ₗ[ℂ] W.V)
  (he : ∀ X v, W.action X (e v) =
    e (Z.action (Q.projection X) v + LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v))
  (a : Q.stage.NegativeGrading)
  (ha : C.lie (Q.ambientPair.inclusion a.tangent) = heightMatrix d)
  (s : ℂ) (hs : ∀ y, W.action a.grading y = s • y)
local notation "Y" => Q.stage.coinduction.obj W
local notation "ε" => inducingEvaluation (P := Q.ambientPair) (Q := Q.parabolicPair)
  Q.parabolic W Q.ambientPairPresentation.preservesBracket
local notation "H" => Q.ambientPair.inclusion a.tangent

include he hs in
theorem normalized_counit :
    Q.AngularCounit (Y).action Z (e.symm.toLinearMap.comp (ε)) H s := by
  constructor
  · intro x y
    let X := LieSubalgebra.inclusion Q.levi_le x
    have h₀ := (inducingEvaluation_intertwines (P := Q.ambientPair) (Q := Q.parabolicPair)
      Q.parabolic W Q.ambientPairPresentation.preservesBracket).1 X y
    change (ε) ((Y).action x.val y) = W.action X ((ε) y) at h₀
    have h₁ := he X (e.symm ((ε) y))
    rw [e.apply_symm_apply,show Q.projection X = x from Q.projection_levi x] at h₁
    change e.symm ((ε) ((Y).action x.val y)) = _
    rw [h₀,h₁,e.symm_apply_apply]
    rfl
  intro y hy h
  apply a.evaluation_detects W s hs hy
  exact e.symm.injective (h.trans (map_zero e.symm).symm)

include he hs ha in
theorem angular_coefficient (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    (v : (Y).V) (hv : (Y).action H v = s • v) (hn : (ε) v ≠ 0)
    (hT : ∀ T, ∃ z : ℂ, W.action (Q.parabolicPair.inclusion T) ((ε) v) = z • (ε) v)
    (hD : ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
      W.action (Q.parabolicPair.inclusion T) ((ε) v) =
        (d.angularTrace 0 (diagonal b) + d.radicalSum b) • (ε) v) :
    (∃ f, Q.AxisEvaluation (Y).action v f) ∧
      ∀ x, Q.AngularEigen (Y).action x → ∃ c : ℂ, x = c • v := by
  let t := e.symm.toLinearMap.comp (ε)
  have h : Q.AngularCounit (Y).action Z t H s := Q.normalized_counit Z W e he a s hs
  have ht : Q.AngularVector (fun _ ↦ false) Z.action (t v) :=
    fun x hx ↦ by
      simpa only [t, LinearMap.comp_apply, LinearEquiv.coe_coe, UnitaryBlockDatum.orient_none] using
        Q.angular_of_inflated_vector Z W e he ((ε) v) hT hD x hx
  have hne : t v ≠ 0 := fun hh ↦ hn (e.symm.injective (hh.trans (map_zero e.symm).symm))
  have hi := h.initial v ha hv ht
  exact ⟨h.of_normalized v hZ hd hne ht hi,h.proportional v hd hZ a.tangent rfl hne hv hi⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
