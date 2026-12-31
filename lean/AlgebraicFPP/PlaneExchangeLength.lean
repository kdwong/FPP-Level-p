import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactImage

/-! Highest weights on the compact four-dimensional orthogonal block. -/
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

namespace PlaneRotation
open PlaneInduction CompactPlane TauCeti.Comodule
variable {r : ℕ} (T : Fin r → AlgebraicGroupLieAlgebra ℂ A)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)
    (J Y : Representations.{0} A₀)

open PlaneExchange

/-- The common highest line for the two compact simple roots, with
the characters of all the other circles recorded. -/
def ExchangeHighest (A₀ : GKCoordinates A g) (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g)
    (s t : ℤ) (y : ↥(others i k) → ℤ) : Prop :=
  ∃ a : Fin r → ℤˣ, ∃ C : Placement H (A₀.inclusion ∘ T) a i k,
    (∀ Z ∈ 𝔞, ∀ W, ⁅Z,C.emb W⁆ = 0) ∧
    ∃ L R : AlgebraicGroupLieAlgebra ℂ A, A₀.inclusion L = C.emb X ∧ A₀.inclusion R = C.emb U ∧
      ∃ v : V, v ≠ 0 ∧
      tangentAction c (T i) v = ((a i).val * (s:ℂ)) • v ∧
      tangentAction c (T k) v = ((a k).val * (t:ℂ)) • v ∧
      tangentAction c L v = 0 ∧ tangentAction c R v = 0 ∧
      ∀ j : ↥(others i k), tangentAction c (T j.val) v = (y j:ℂ) • v

def LeastExchange (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g) : Prop :=
  ∃ s t y, ExchangeHighest (A₀ := A₀) T c H i k 𝔞 s t y ∧
    ∀ v, ContainsWeights T J (exchangeBall i k v) →
      (s+2)^2+t^2+∑ j,(y j)^2 ≤ v

theorem least_exchange (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g)
    (p : J.V →ₗ[ℂ] V) (hp : CompactProjection c J p) (v : J.V)
    (h : MinimumWeight T J H i k 𝔞 v) (hn : p v ≠ 0) :
    LeastExchange T c J H i k 𝔞 := by
  obtain ⟨a,C,⟨L,hL⟩,⟨R,hR⟩,hZ,s,t,y,hm,hv,hy⟩ := h
  change A₀.inclusion L = C.emb X at hL
  change A₀.inclusion R = C.emb U at hR
  refine ⟨s,t,y,⟨a,C,hZ,L,R,hL,hR,p v,hn,?_,?_,?_,?_,?_⟩,Minimum.exchange_length hm⟩
  · have he : J.action (C.emb h₁) v = (s:ℂ) • v := hv.left
    rw [hp,C.first,map_smul,LinearMap.smul_apply,he,map_smul,map_smul,mul_smul]
  · have he : J.action (C.emb h₂) v = (t:ℂ) • v := hv.right
    rw [hp,C.second,map_smul,LinearMap.smul_apply,he,map_smul,map_smul,mul_smul]
  · rw [hp,hL,show J.action (C.emb X) v = 0 from hv.first,map_zero]
  · rw [hp,hR,show J.action (C.emb U) v = 0 from hv.second,map_zero]
  intro j
  rw [hp,hy j,map_smul]

theorem retain_exchange (H : g) (i k : Fin r) (𝔞 : Submodule ℂ g)
    (hv : PreservesTypes J Y (fun c ↦ LeastExchange T c J H i k 𝔞)) :
    PlaneProjection.Retains J.V Y.V J.coaction Y.coaction (MinimumWeight T J H i k 𝔞) := by
  apply retains_of_types J Y hv
  exact fun {_} [_] [_] [_] [_] c ↦ least_exchange T c J H i k 𝔞

#print axioms retain_exchange
end PlaneRotation
end ClassicalFPP.SectionSeven
