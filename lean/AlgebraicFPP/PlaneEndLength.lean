import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactImage

/-! The spin representation on the last odd block of a relative Levi. -/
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

open SpinClifford
variable {I : Type} [Fintype I] {X : Type} [AddCommGroup X] [Module ℂ X]
  (E : AlgebraicGroupLieAlgebra ℂ A) (K : I → I → AlgebraicGroupLieAlgebra ℂ A)
  (Φ : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
  (D : Finset I) (θ : ℂ) (b : ℕ) (i : Fin r)

/-- A constituent whose restriction to the odd compact summand contains
the spin representation, with the indicated characters on the circles. -/
def SpinCharacter (q : ℝ) (y : ↥(others i i) → ℤ) : Prop :=
  ∃ (a : ℤˣ) (f : X →ₗ[ℂ] V), f ≠ 0 ∧
    PlaneEnd.Row Φ D (tangentAction c E) (fun i j ↦ tangentAction c (K i j)) (a.val*θ) (q:ℂ) f ∧
    ∀ j : ↥(others i i), ∀ w, tangentAction c (T j.val) (f w) = (y j:ℂ) • f w

def LeastSpinCharacter : Prop :=
  ∃ q y, SpinCharacter T c E K Φ D θ i q y ∧
    ∀ w (m : Fin b → ℕ) z, ContainsWeights T J (oddBox i w m z) →
      endLength i q (0 : Fin b → ℕ) y ≤ endLength i w m z

theorem least_spin_character (p : J.V →ₗ[ℂ] V) (hp : CompactProjection c J p)
    (v : J.V) (h : PlaneEnd.MinimumWeight T E K Φ D θ b i J v) (hn : p v ≠ 0) :
    LeastSpinCharacter T c J E K Φ D θ b i := by
  obtain ⟨a,q,y,hm,f,hf,hy,u,rfl⟩ := h
  refine ⟨q,y,⟨a,p.comp f,?_,⟨?_,?_⟩,?_⟩,Minimum.odd_length hm⟩
  · exact fun he ↦ hn (LinearMap.congr_fun he u)
  · intro s
    rw [LinearMap.comp_apply,hp,hf.even,map_smul]
  · intro s hs t ht hst w
    rw [LinearMap.comp_apply,hp,LinearMap.comp_apply]
    exact congrArg p (hf.odd s hs t ht hst w)
  intro j w
  rw [LinearMap.comp_apply,hp,hy j,map_smul]

#print axioms least_spin_character
end PlaneRotation
end ClassicalFPP.SectionSeven
