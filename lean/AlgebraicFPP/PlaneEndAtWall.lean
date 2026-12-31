import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndRoot
import AlgebraicFPP.PlaneOtherExchange

/-! The short root at the unique zero axis of the given coarse grading. -/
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

namespace PlaneEnd
open PlaneInduction CompactPlane SpinClifford
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D


variable {I : Type} [Fintype I] {X Y V : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    {u : V} {r : ℕ} {l : Fin r → ℕ} {j : Fin r}
    (C : EvenRow (increment l j) u) (e : PairedAxes r I)
    (f : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
    {θ x : ℂ} {b : ℕ}
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (H : F₀.parabolicData.parabolic)
    {J₁ : Representations.{0} A₀} (R₁ : (F₀.parameterFunctor χ hb).obj D ⟶ J₁)
    (A₁ : AlgebraicGroupLieAlgebra ℂ A) (B₁ : I → I → AlgebraicGroupLieAlgebra ℂ A)
    (c : TauCeti.Comodule ℂ A Y)

local notation "A₂" => A₀.inclusion A₁
local notation "B₂" => fun i j ↦ A₀.inclusion (B₁ i j)
local notation "δ" => fun t ↦ rowAction c (tangentFunctional A t)

open OrdinaryGrading Axes
variable {G J : Type} [LieRing G] [LieAlgebra ℂ G] [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} (φ : G ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra Q)
    (j₀ : g →ₗ⁅ℂ⁆ G) (T₀ : G) (R : PairedLines (Fin r × Bool) J) (odd : I ↪ J)
local notation "emb" => ((skewAdjointMatricesLieSubalgebra Q).incl.comp φ.toLieHom).comp j₀

open PlaneRotation
open OrdinaryGrading.PairedLines
variable [FiniteDimensional ℂ X]
    {z₀ : Fin r → ℝ} {M₀ : m →ₗ⁅ℂ⁆ Matrix J J ℂ}
local notation "r₀" => fun n ↦ F₀.parabolicData.ambientPair.inclusion (T n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))

theorem end_at_wall {y : Fin r → ℝ} (i : Fin r)
    (hs : Q.transpose = Q) (hq : Q * Q = 1) (hi : Function.Injective j₀)
    (hcent : ∀ X, (∃ Y, j₀ Y = X) ↔ ⁅T₀,X⁆ = 0)
    (hy : ∀ k, y k = 0 ↔ k = i)
    (hT : (φ T₀).val = ∑ k, (y k:ℂ) • R.block k)
    (hH : (φ (j₀ H.val)).val = R.block i)
    (hrank : Fintype.card J + 1 = 4*r + 2*b) (hodd : Fintype.card I + 1 = 2*r + 2*b)
    (he : ∀ k, odd (e k) = R.v k)
    (hdis : ∀ k t, R.u k ≠ odd t)
    (hE : (φ (j₀ (A₂))).val = skewUnit (R.u (i,true)) (R.u (i,false)))
    (hK : ∀ a ∈ endAxes e i, ∀ t ∈ endAxes e i, a ≠ t →
      (φ (j₀ ((B₂) a t))).val = skewUnit (odd t) (odd a))
    (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i) (hu : l i ≤ 2*b+1)
    (hx : x ≠ (l i:ℂ)/2)
    (hf : Function.Surjective (TensorProduct.lift f))
    (h : RotationLaw C e f F θ
      (fun n ↦ (δ) (F₀.parabolicData.compact.tangent (T n))))
    (hc : ∀ w, ∀ v ∈ C.space w, Row F (endAxes e i) ((δ) A₁) (fun a t ↦ (δ) (B₁ a t))
      θ ((w i:ℂ)/2) (f v))
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hF : F₀.MeetsCompact)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*x) (hχ' : (χ.value:B) = 1)
    (hI : D.IsIrreducible)
    (hsup : WeightSpan l j (fun n ↦ (δ) (F₀.parabolicData.compact.tangent (T n))))
    (S : Signed R Q 1)
    (C₀ : PlaneCoordinates A₀ (emb) (r₀) R Q θ y)
    (E : PlaneCoordinates L₀ M₀ (fun n ↦ L₀.inclusion (T n)) R Q θ z₀)
    (hm : ∀ Y, ∃ W : F₀.parabolicData.parabolic, (emb) W.val = M₀ Y ∧ F₀.parabolicData.projection W = Y)
    (hf₀ : ∀ n, Isolated z₀ n)
    (hu₀ : ∀ n ∈ others i i, Isolated y n)
    (hmin : ∀ (a : ℤˣ) (q : ℝ) (z : ↥(others i i) → ℤ), LeastSpin (T₁) (fun n : ↥(others i i) ↦ n.val) i b q z →
      ∀ p : X →ₗ[ℂ] (J₀).V, Row F (endAxes e i) ((J₀).action (A₂))
        (actionK (J₀).action (B₂)) (a.val*θ) (q:ℂ) p →
        (∀ n s, (J₀).action ((r₀) (n:↥(others i i)).val) (p s) = (z n:ℂ) • p s) →
        (∀ s, linearMap R₁ (p s) = 0) → p = 0) :
    Detects c R₁ := by
  let w : ↥(others i i) → Fin r := Subtype.val
  have h₁ := E.separate S (U := others i i) (fun n _ ↦ hf₀ n) w hθ (fun n ↦ n.property)
  have h₂ := PlaneCoordinates.compatible S hu₀ w F₀ T M₀ C₀ hθ (fun n ↦ n.property) hm
  have hn : i ∉ others i i := by simp
  refine end_comparison F₀ hb χ D C e f T H R₁ A₁ B₁ c φ j₀ T₀ R odd w
    (supported (emb) R (others i i)) (supported M₀ R (others i i)) i hs hq hi hcent hy hT hH
    hrank hodd he hdis hE hK hθ hl hu hx hf h hc hS hF hr hD hχ hχ' hI hsup h₁ h₂
    (fun n ↦ C₀.member n.property) ?_ ?_ hmin
  · exact fun Z hz ↦ even_end C₀ hu₀ hz hn hE
  exact fun Z hz s hs t ht hst ↦ odd_end C₀ hu₀ e odd he hdis hz hn hs ht (hK s hs t ht hst)

#print axioms end_at_wall
end PlaneEnd
end ClassicalFPP.SectionSeven
