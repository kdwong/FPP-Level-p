import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMinimumProjection

/-! Retention of the tensor product of a lowest circle weight and odd spin. -/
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


open PlaneRotation OrdinaryGrading OrdinaryGrading.PairedLines
variable {J₀ J₁ : Representations.{0} A₀}
  {r : ℕ} (T : Fin r → AlgebraicGroupLieAlgebra ℂ A)
  (f : J₀ ⟶ J₁)

local notation "T₀" => fun n ↦ A₀.inclusion (T n)
local notation "d₀" => fun n ↦ J₀.action ((T₀) n)


namespace PlaneEnd
open SpinClifford
variable {I : Type} [Fintype I] {X : Type} [AddCommGroup X] [Module ℂ X]
  (E : AlgebraicGroupLieAlgebra ℂ A) (K : I → I → AlgebraicGroupLieAlgebra ℂ A)
  (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
  (U : Finset I) (θ : ℂ) (b : ℕ) (i : Fin r)

local notation "E₀" => A₀.inclusion E
local notation "K₀" => fun s t ↦ A₀.inclusion (K s t)

def MinimumWeight (J₀ : Representations.{0} A₀) (v : J₀.V) : Prop :=
  ∃ (a : ℤˣ) (q : ℝ) (y : ↥(others i i) → ℤ),
    Minimum J₀ T (oddTest (fun n : ↥(others i i) ↦ n.val) i b)
      (q^2 + oddNorm (b := b) 0 + ((∑ j,(y j)^2 : ℤ):ℝ)) ∧
    ∃ p : X →ₗ[ℂ] J₀.V, Row F U (J₀.action (E₀)) (actionK J₀.action (K₀)) (a.val*θ) (q:ℂ) p ∧
      (∀ n s, J₀.action ((T₀) (n:↥(others i i)).val) (p s) = (y n:ℂ) • p s) ∧
      v ∈ LinearMap.range p

theorem lowest_of_image
    (h : LowestInImage f (MinimumWeight T E K F U θ b i J₀)) :
    LowestAction T f (E₀) (K₀) F U θ b i := by
  intro a q y hm p hp hy hf
  apply LinearMap.ext
  intro s
  apply h.injective f (p s) (hf s)
  intro e he
  refine ⟨a,q,y,hm,e.comp p,⟨?_,?_⟩,?_,s,rfl⟩
  · intro t
    exact (he _ ⟨E,rfl⟩ (p t)).trans ((congrArg e (hp.even t)).trans (map_smul e _ _))
  · intro s hs t ht hst w
    exact (he _ ⟨K s t,rfl⟩ (p w)).trans (congrArg e (hp.odd s hs t ht hst w))
  intro n t
  exact (he _ ⟨T n.val,rfl⟩ (p t)).trans ((congrArg e (hy n t)).trans (map_smul e _ _))

#print axioms lowest_of_image
end PlaneEnd
end ClassicalFPP.SectionSeven
