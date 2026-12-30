import ClassicalFPP.SectionSixPairSubquotient
import ClassicalFPP.SectionSixPairForms
import ClassicalFPP.SectionThreeSelectedQuotientForm

/-! Dependence of the compact action on the continuous parameter. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, by simp⟩ : Ray)
local notation "oneRay" => (⟨1, by simp⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P}
  {S J : Ray → Representations.{0} P}

abbrev compactAt (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (D : Representations.{0} P) : Representation ℂ K D.V :=
  (pointRepresentation D.coaction).comp κ

abbrev typeAt (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (δ : CompactType A) : Representation ℂ K (Fin δ.dim → ℂ) :=
  (pointRepresentation δ.action).comp κ

/-- Evaluation in a common compact realization of normalized induction.
The formula at the identity involves only the change in the inducing
differential. Compact translates of evaluation separate the sections. -/
structure CompactAction
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (γ : PairConjugation P) (S : Ray → Representations.{0} P) where
  E : ∀ t, (compactAt κ (S o)).Equiv (compactAt κ (S t))
  π : Ray → (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (S o).V
  intertwines : ∀ t X v, E t (π t X v) = (S t).action X (E t v)
  F : Type
  [add : AddCommGroup F]
  [mod : Module ℂ F]
  ev : (S o).V →ₗ[ℂ] F
  separates : ∀ v : (S o).V, (∀ k, ev (compactAt κ (S o) k v) = 0) → v = 0
  ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g₀)
  real : ∀ X, ζ (γ.lie X) = conj (ζ X)
  evaluation : ∀ (t : Ray) (X : ℂ ⊗[ℝ] g₀) (v : (S o).V),
    ev (π t X v - π o X v) = ((t.val : ℂ) * ζ X) • ev v

attribute [instance] CompactAction.add CompactAction.mod

namespace CompactAction
variable (C : CompactAction κ γ S)

def direction : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ (S o).V :=
  (C.π oneRay).toLinearMap - (C.π o).toLinearMap

theorem equivariant (t : Ray) (k : K) (X : ℂ ⊗[ℝ] g₀) (v : (S o).V) :
    compactAt κ (S o) k (C.π t X v) =
      C.π t (atPoint (κ k).ofConv P.adjoint X) (compactAt κ (S o) k v) := by
  apply (C.E t).toLinearEquiv.injective
  have he (u : (S o).V) :
      C.E t (compactAt κ (S o) k u) = compactAt κ (S t) k (C.E t u) :=
    (C.E t).toIntertwiningMap.isIntertwining _ _ k u
  change C.E t _ = C.E t _
  rw [he, C.intertwines, C.intertwines, he]
  exact Representations.atPoint_action (S t) (κ k).ofConv X _

theorem translated (k : K) (X : ℂ ⊗[ℝ] g₀) (v : (S o).V) :
    C.ev (compactAt κ (S o) k (C.direction X v)) =
      C.ζ (atPoint (κ k).ofConv P.adjoint X) • C.ev (compactAt κ (S o) k v) := by
  change C.ev (compactAt κ (S o) k (C.π oneRay X v - C.π o X v)) = _
  rw [map_sub, C.equivariant, C.equivariant, C.evaluation]
  simp

theorem affine (t : Ray) (X : ℂ ⊗[ℝ] g₀) :
    lift ℂ (C.π t) (UniversalEnvelopingAlgebra.ι ℂ X) =
      (C.π o).toLinearMap X + (t.val : ℂ) • C.direction X := by
  rw [lift_ι_apply]
  apply LinearMap.ext
  intro v
  change C.π t X v = C.π o X v + (t.val : ℂ) • C.direction X v
  apply sub_eq_iff_eq_add'.mp
  apply sub_eq_zero.mp
  apply C.separates
  intro k
  rw [map_sub (compactAt κ (S o) k), map_sub C.ev, map_sub (compactAt κ (S o) k),
    C.equivariant, C.equivariant, C.evaluation, map_smul (compactAt κ (S o) k),
    map_smul C.ev, C.translated, mul_smul, sub_self]

theorem real_coefficient (hfixed : ∀ k, γ.coordinate.point (κ k) = κ k)
    (hreal : ∀ z, γ.lie z = complexificationConjugation g₀ z)
    (k : K) (Y : g₀) :
    conj (C.ζ (atPoint (κ k).ofConv P.adjoint (1 ⊗ₜ[ℝ] Y))) =
      C.ζ (atPoint (κ k).ofConv P.adjoint (1 ⊗ₜ[ℝ] Y)) := by
  rw [← C.real, γ.adjoint, hfixed, hreal, complexificationConjugation_tmul, map_one]

end CompactAction
end ClassicalFPP.SectionSix
