import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeLocal
import AlgebraicFPP.PlaneRootDetection

/-! The two-plane exchange on compact multiplicities. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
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
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneExchange
open PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

variable {r : ℕ} {i k j : Fin r} {l : Fin r → ℕ}
    {x : Fin r → ℝ} {h y b : ℝ} {m₀ : ℕ}

open CompactPlane

variable (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
local notation "R₀" => fun n ↦ F₀.parabolicData.ambientPair.inclusion (T n)

variable (H : F₀.parabolicData.parabolic)
    {J₁ : Representations.{0} A₀} (R₁ : (F₀.parameterFunctor χ hb).obj D ⟶ J₁)

theorem detects
    (hx : Planes m₀ l x h) (J : FirstDegree l x h j) (hv : 0 ≤ b)
    (hd : i ≠ k) (hk : l k ≤ l i) (hy : 0 ≤ y) (hc : Crossing l x h b i k y)
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hq : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*(y:ℂ)) (hχ' : (χ.value:B) = 1)
    (ho : OnLowest F₀ hb χ D T H R₁ l i k y)
    (hs : ∀ a, ∃ B₀ : Placement H.val (R₀) a i k,
      B₀.emb X ∈ A₀.inclusion.range ∧ B₀.emb U ∈ A₀.inclusion.range)
    {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    (c : TauCeti.Comodule ℂ A Y₀) (hF : F₀.MeetsCompact)
    (hsup : WeightSpan l j (fun n ↦ rowAction c (tangentFunctional A
      (F₀.parabolicData.compact.tangent (T n))))) :
    Detects c R₁ := by
  let _ := c
  let _ := (J₀).coaction
  intro p hp
  apply zero_of_fibre c F₀ hb χ D hF p
  have he (n : Fin r) (u : Y₀) : (J₀).action ((R₀) n) (p u) =
      p (rowAction c (tangentFunctional A (F₀.parabolicData.compact.tangent (T n))) u) := by
    have e : (R₀) n = A₀.inclusion (F₀.parabolicData.compact.tangent (T n)) :=
      DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T n)
    rw [e,(J₀).differential]
    exact differential_natural _ p u
  have hz := evaluation_kernel F₀ hb χ D T H R₁ hx J hv hd hk hy hc hS hr hq hD hχ hχ' ho hs
    hsup p.toLinearMap hp he (compact_range c (W := (J₀)) p)
  exact fun v ↦ LinearMap.congr_fun hz v

#print axioms detects
end PlaneExchange
end ClassicalFPP.SectionSeven
