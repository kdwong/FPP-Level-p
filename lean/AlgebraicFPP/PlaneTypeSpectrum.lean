import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStandardInStages

/-! Shifted compact lengths calculated in the two wall Cartan subalgebras. -/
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
    (J : Representations.{0} A₀)

def SupportsWeights (S : Set (Fin r → ℂ)) : Prop :=
  Submodule.span ℂ {v : V | ∃ z ∈ S, ∀ i, rowAction c (tangentFunctional A (T i)) v = z i • v} = ⊤

def ContainsWeights (S : Set (Fin r → ℂ)) : Prop :=
  letI := J.coaction
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (c : TauCeti.Comodule ℂ A V),
    letI := c
    (∃ p : Hom ℂ A V J.V, p ≠ 0) ∧ SupportsWeights T c S

theorem spectrum_of_weights (S : Set (Fin r → ℂ)) (S₀ : Set (Fin r → ℤ))
    (h : ContainsWeights T J S)
    (hs : ∀ z : Fin r → ℤ, (fun i ↦ (z i:ℂ)) ∈ S → z ∈ S₀) :
    Spectrum J T S₀ := by
  obtain ⟨Y,add,sc,fin,a,p,ha⟩ := h
  refine ⟨Y,add,sc,fin,a,p,?_⟩
  intro W _ _ f hf
  obtain ⟨v,hv,hn⟩ : ∃ v ∈ {v : Y | ∃ z ∈ S, ∀ i, rowAction a (tangentFunctional A (T i)) v =
        z i • v}, f v ≠ 0 := by
    by_contra! hn
    apply hf
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    unfold SupportsWeights at ha
    rw [←ha]
    exact Submodule.span_le.mpr (fun v hv ↦ LinearMap.mem_ker.mpr (hn v hv))
  obtain ⟨q,hq,hv⟩ := hv
  refine ⟨q,v,hn,hv,fun z hz ↦ hs z ?_⟩
  exact (funext hz) ▸ hq

variable {T J}

def Remaining (i k : Fin r) := fun n : ↥(others i k) ↦ n.val

/-- The squared norm of a weight after placing the larger of the
two absolute coordinates first and translating by twice the half sum. -/
def exchangeLength (i k : Fin r) (z : Fin r → ℤ) : ℤ :=
  (max |z i| |z k| + 2)^2 + (min |z i| |z k|)^2 + cost (Remaining i k) z

def exchangeBall (i k : Fin r) (d : ℤ) : Set (Fin r → ℂ) :=
  { q | ∀ z : Fin r → ℤ, q = (fun j ↦ (z j:ℂ)) → exchangeLength i k z ≤ d }

theorem to_exchange_test (i k : Fin r) (d : ℤ) (z : Fin r → ℤ)
    (h : (fun j ↦ (z j:ℂ)) ∈ exchangeBall i k d) :
    z ∈ exchangeTest (Remaining i k) i k d := by
  let X := max |z i| |z k|
  let Y := min |z i| |z k|
  refine ⟨X,Y,|z i|,|z k|,?_,abs_abs _,abs_abs _,h z rfl⟩
  have hl := abs_nonneg (z i)
  have hr := abs_nonneg (z k)
  unfold ExchangeWeight X Y
  rw [abs_of_nonneg (add_nonneg hl hr),abs_le]
  rcases le_total |z i| |z k| with he|he
  · rw [max_eq_right he,min_eq_left he]
    omega
  rw [max_eq_left he,min_eq_right he]
  omega

theorem Minimum.exchange_length {i k : Fin r} {d : ℤ}
    (h : Minimum J T (exchangeTest (Remaining i k) i k) d)
    (v : ℤ) (hv : ContainsWeights T J (exchangeBall i k v)) : d ≤ v :=
  h v (spectrum_of_weights T J _ _ hv (to_exchange_test i k v))

#print axioms Minimum.exchange_length
end PlaneRotation
end ClassicalFPP.SectionSeven
