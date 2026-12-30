import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisInflation
import AlgebraicFPP.UnitaryAxisContraction

/-! The sign of the extremal coefficient in ordinary coinduction. -/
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
  (grade : Q.stage.NegativeGrading)
  (ha : C.lie (Q.ambientPair.inclusion grade.tangent) = heightMatrix d)
  (s : ℂ) (hs : ∀ y, W.action grade.grading y = s • y)
local notation "Y" => Q.stage.coinduction.obj W
local notation "ε" => inducingEvaluation (P := Q.ambientPair) (Q := Q.parabolicPair)
  Q.parabolic W Q.ambientPairPresentation.preservesBracket
local notation "H" => Q.ambientPair.inclusion grade.tangent

open Polynomial
local notation "σ" => UniversalEnvelopingAlgebra.lift ℂ (Y).action

include he hs ha in
/-- For some real polynomial the weighted product has positive
coefficient at the initial angular line. Its negative, when scalar on
the vector, consequently has strictly negative real part. -/
theorem negative_coefficient (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    (v : (Y).V) (hv : (Y).action H v = s • v) (hn : (ε) v ≠ 0)
    (hT : ∀ T, ∃ z : ℂ, W.action (Q.parabolicPair.inclusion T) ((ε) v) = z • (ε) v)
    (hD : ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
      W.action (Q.parabolicPair.inclusion T) ((ε) v) =
        (d.angularTrace 0 (diagonal b) + d.radicalSum b) • (ε) v)
    {r : Bool} {a b : Fin d.length} (hab : a ≤ b) (hgap : d.IntervalParameter a b r)
    (w : Fin d.length → Fin d.length → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hsupp : ∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ b)
    (hp : 0 < w a a) :
    ∃ P' : ℝ[X], ∀ c : ℂ, σ (-weightedProduct C d r w P') v = c • v → c.re < 0 := by
  obtain ⟨⟨f,hf⟩,hu⟩ := Q.angular_coefficient Z W e he grade ha s hs hd hZ v hv hn hT hD
  have hz (t : ℂ) (ht : t.re < s.re) (y : (Y).V) (hy : (Y).action H y = t • y) :
      y = 0 := grade.vanishing_below W s hs ht hy
  obtain ⟨P',hP⟩ := hf.positive_original hd hu H ha hv hz hab hgap w hw hsupp hp
  refine ⟨P',fun c hc ↦ ?_⟩
  have h := congrArg f hc
  rw [map_neg,LinearMap.neg_apply,map_neg,map_smul,hf.normalize,smul_eq_mul,mul_one] at h
  rw [← h,Complex.neg_re]
  exact neg_neg_of_pos hP

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
