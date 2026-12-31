import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangePlacement

/-! The kernel estimate for the standard intertwiner on the two-plane Levi. -/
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

/-- Action on lowest compact types, in the two orientations of the
four-dimensional block. The comparison uses the two compact root
strings and the norm shifted by twice the compact half-sum. -/
def LowestAt (l : Fin r → ℕ) (i k : Fin r) (y : ℝ)
    (a : Fin r → ℤˣ) (B₀ : Placement H.val (R₀) a i k) : Prop :=
  (y = 0 → Function.Injective (linearMap R₁)) ∧
  (0 < y → ∀ (s t : ℤ) (v : (J₀).V), v ≠ 0 →
    High ((J₀).action.comp B₀.emb) s t v →
    (∀ A B p q : ℤ, ExchangeWeight A B p q → (l i:ℤ) ≤ |p| →
      (l k:ℤ) ≤ |q| → (s+2)^2+t^2 ≤ (A+2)^2+B^2) → linearMap R₁ v ≠ 0)

def OnLowest (l : Fin r → ℕ) (i k : Fin r) (y : ℝ) : Prop :=
  ∀ a, ∃ B₀ : Placement H.val (R₀) a i k,
    B₀.emb X ∈ A₀.inclusion.range ∧ B₀.emb U ∈ A₀.inclusion.range ∧
      LowestAt F₀ hb χ D T H R₁ l i k y a B₀

theorem LowestAt.avoids (hy : 0 ≤ y)
    (a : Fin r → ℤˣ) (B₀ : Placement H.val (R₀) a i k)
    (hr : LowestAt F₀ hb χ D T H R₁ l i k y a B₀)
    (v : (J₀).V) (hv : v ∈ LinearMap.ker (linearMap R₁))
    (he : High ((J₀).action.comp B₀.emb) (l i) (l k) v) : (ev₀) v = 0 := by
  suffices v = 0 by rw [this,map_zero]
  change linearMap R₁ v = 0 at hv
  rcases hy.eq_or_lt with hy|hy
  · exact hr.1 hy.symm (hv.trans (map_zero _).symm)
  by_contra hn
  apply hr.2 hy (l i) (l k) v hn (by exact_mod_cast he) _ hv
  intro A B p q hw hp hq
  exact (exchange_lowest hw (by omega) (by omega) hp hq).1

theorem evaluation_kernel
    (hx : Planes m₀ l x h) (J : FirstDegree l x h j) (hv : 0 ≤ b)
    (hd : i ≠ k) (hk : l k ≤ l i) (hy : 0 ≤ y) (hc : Crossing l x h b i k y)
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hq : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*(y:ℂ)) (hχ' : (χ.value:B) = 1)
    (ho : OnLowest F₀ hb χ D T H R₁ l i k y)
    {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    {T₀ : Fin r → End ℂ Y₀} (hsup : WeightSpan l j T₀)
    (p : Y₀ →ₗ[ℂ] (J₀).V) (hp : ∀ u, linearMap R₁ (p u) = 0)
    (ht : ∀ n u, (J₀).action ((R₀) n) (p u) = p (T₀ n u))
    (hrg : ∀ Z ∈ A₀.inclusion.range, ∀ w ∈ LinearMap.range p,
      (J₀).action Z w ∈ LinearMap.range p) :
    (ev₀).comp p = 0 := by
  apply kernel hS (fun n ↦ PlaneInduction.rotation F₀ hb χ D hχ' (T n))
    hx J hv hd hk hc hsup (LinearMap.ker (linearMap R₁)) _ ht
  · intro a
    obtain ⟨B₀,hX,hU,hb₀⟩ := ho a
    refine ⟨_,_,B₀.rotation (J₀),⟨ht,hrg _ hX,hrg _ hU⟩,
      evaluation_placed F₀ hb χ D H hr hq hD y hχ B₀,?_,
      LowestAt.avoids F₀ hb χ D T H R₁ hy a B₀ hb₀⟩
    intro Z w hw
    change linearMap R₁ ((J₀).action (B₀.emb Z) w) = 0
    change linearMap R₁ w = 0 at hw
    exact ((morphism_intertwines R₁).1 (B₀.emb Z) w).trans (by rw [hw,map_zero])
  · rintro _ ⟨u,rfl⟩
    exact hp u

#print axioms evaluation_kernel
end PlaneExchange
end ClassicalFPP.SectionSeven
