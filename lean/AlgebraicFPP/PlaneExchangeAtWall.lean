import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeRoot
import AlgebraicFPP.PlaneOtherExchange

/-! The signed exchange at an isolated level of the given coarse grading. -/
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
open PlaneRotation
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


open OrdinaryGrading OrdinaryGrading.PairedLines
open scoped Matrix
variable {N : Type} [Fintype N] [DecidableEq N]
    {Θ : Matrix N N ℂ} {θ s : ℂ} {y₀ z₀ σ : Fin r → ℝ} {t : ℝ}
    {L : g →ₗ⁅ℂ⁆ Matrix N N ℂ} {M₀ : m →ₗ⁅ℂ⁆ Matrix N N ℂ}
    {R : PairedLines (Fin r × Bool) N}
local notation "T₀" => fun n ↦ (J₀).action ((R₀) n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
theorem exchange_at_wall
    (hx : Planes m₀ l x h) (J : FirstDegree l x h j) (hv : 0 ≤ b)
    (hd : i ≠ k) (hk : l k ≤ l i) (hy : 0 ≤ y) (hc : Crossing l x h b i k y)
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hq : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*(y:ℂ)) (hχ' : (χ.value:B) = 1)
    (hI : D.IsIrreducible)
    (S : Signed R Θ 1) (ht : θ*θ = -1)
    (C : PlaneCoordinates A₀ L (R₀) R Θ θ y₀)
    (E : PlaneCoordinates L₀ M₀ (fun n ↦ L₀.inclusion (T n)) R Θ θ z₀)
    (hm : ∀ Y, ∃ W : F₀.parabolicData.parabolic, L W.val = M₀ Y ∧ F₀.parabolicData.projection W = Y)
    (hf : ∀ n, Isolated z₀ n)
    (hu : ∀ n ∈ others i k, Isolated y₀ n)
    (hσ : ∀ n, σ n * σ n = 1) (p : PairAt y₀ σ t i k) (hs : s = 1 ∨ s = -1)
    (hh : L H.val = s • ((σ i:ℂ) • R.block i - (σ k:ℂ) • R.block k))
    (hcomp : ∀ X, (L X)ᵀ = -L X → X ∈ A₀.inclusion.range)
    (h₀ : y = 0 → Function.Injective (linearMap R₁))
    (hblock : ∀ a, ∀ B₀ : Placement H.val (R₀) a i k,
      B₀.emb X ∈ A₀.inclusion.range → B₀.emb U ∈ A₀.inclusion.range →
      (∀ Z ∈ supported L R (others i k), ∀ W, ⁅Z,B₀.emb W⁆ = 0) →
      (0 < y → ∀ (s t : ℤ) (z : ↥(others i k) → ℤ), Least (T₁) (fun n : ↥(others i k) ↦ n.val) i k s t z →
        ∀ v : (J₀).V, High ((J₀).action.comp B₀.emb) s t v →
          (∀ n, (T₀) (n:↥(others i k)).val v = (z n:ℂ) • v) → linearMap R₁ v = 0 → v = 0))
    {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    (c : TauCeti.Comodule ℂ A Y₀) (hF : F₀.MeetsCompact)
    (hsup : WeightSpan l j (fun n ↦ rowAction c (tangentFunctional A
      (F₀.parabolicData.compact.tangent (T n))))) :
    Detects c R₁ := by
  let u : ↥(others i k) → Fin r := Subtype.val
  have h₁ := E.separate S (U := others i k) (fun n _ ↦ hf n) u ht (fun n ↦ n.property)
  have h₂ := PlaneCoordinates.compatible S hu u F₀ T M₀ C ht (fun n ↦ n.property) hm
  refine exchange F₀ hb χ D T H R₁ u (supported L R (others i k)) (supported M₀ R (others i k))
    hx J hv hd hk hy hc hS hr hq hD hχ hχ' hI h₁ h₂ (fun n ↦ C.member n.property) h₀ ?_ c hF hsup
  intro a
  obtain ⟨B₀,hX,hU,hZ⟩ := place C S ht hd hu hσ p hs hh hcomp a
  exact ⟨B₀,hX,hU,hZ,hblock a B₀ hX hU hZ⟩

#print axioms exchange_at_wall
end PlaneExchange
end ClassicalFPP.SectionSeven
