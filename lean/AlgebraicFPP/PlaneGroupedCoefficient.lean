import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFullBlock
import AlgebraicFPP.PlaneParityCriterion

/-! The equal-exponent step in the mixed orthogonal induction.
Here the zero exponents stay with the orthogonal factor. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation]
    {Q : GKCoordinates B l} [Q.Presentation]
    {X : Representations.{0} P} {Z : Representations.{0} Q}

/-- The compact and infinitesimal actions of a full product of
linear blocks with its product determinant orientation. -/
structure LinearBlocks where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  K : Type
  [grp : Group K]
  m : Type
  [lie : LieRing m]
  [alg : LieAlgebra ℂ m]
  χ : K →* ℤˣ
  ρ : Representation ℂ K V
  d : m →ₗ⁅ℂ⁆ End ℂ V
  T : Orientation χ ρ

attribute [instance] LinearBlocks.add LinearBlocks.space LinearBlocks.grp
  LinearBlocks.lie LinearBlocks.alg

/-- The two compact pictures with a common residual factor. The
evaluation is that on the full linear factor. The last identity is
evaluation on the selected coefficient before and after induction. -/
structure Grouping (X : Representations.{0} P) (Z : Representations.{0} Q) where
  small : LinearBlocks
  large : LinearBlocks
  W : Type
  [add : AddCommGroup W]
  [space : Module ℂ W]
  Γ : Set (ℤˣ × End ℂ W)
  C : Type
  [c : Group C]
  H : Type
  [j : Group H]
  κ : C →* WithConv (A →ₐ[ℂ] ℂ)
  hk : SeparatingPointFamily fun a ↦ (κ a).ofConv
  η : H →* WithConv (B →ₐ[ℂ] ℂ)
  hη : SeparatingPointFamily fun a ↦ (η a).ofConv
  i : X.V →ₗ[ℂ] small.V ⊗[ℂ] W
  f : Z.V →ₗ[ℂ] large.V ⊗[ℂ] W
  hi : Function.Injective i
  hf : Function.Injective f
  lifts : Lifts i ((pointRepresentation X.coaction).comp κ) X.action
    (operations small.χ small.ρ small.d Γ)
  descends : Descends i ((pointRepresentation X.coaction).comp κ) X.action
    (operations small.χ small.ρ small.d Γ)
  lifts' : Lifts f ((pointRepresentation Z.coaction).comp η) Z.action
    (operations large.χ large.ρ large.d Γ)
  e : large.V →ₗ[ℂ] small.V
  parity : Preserves large.T.op small.T.op e
  compact : ∀ k, ∃ a : End ℂ large.V, ∀ y, small.ρ k (e y) = e (a y)
  lie : ∀ Y, ∃ a : End ℂ large.V, ∀ y, small.d Y (e y) = e (a y)
  evaluation : Z.V →ₗ[ℂ] X.V
  nonzero : ∃ z, evaluation z ≠ 0
  evaluates : ∀ z, e.rTensor W (f z) = i (evaluation z)

attribute [instance] Grouping.add Grouping.space Grouping.c Grouping.j

/-- A simple summand of the zero induction remains simple after
grouping any of the strictly positive exponents of equal value. The
two simplicity hypotheses concern only the unrestricted products of
linear groups, where one can apply `PlaneCartan.full_angular`. -/
theorem Grouping.irreducible (G : Grouping X Z) (hX : X.IsIrreducible)
    (hs : Full G.small.T G.small.d) (hl : Full G.large.T G.large.d) :
    Z.IsIrreducible := by
  have h := G.descends.simple_range G.hi (joint_of_irreducible G.κ G.hk X hX)
    G.lifts.stable_range
  obtain ⟨z,hz⟩ := G.nonzero
  have h₀ : G.e.rTensor G.W (G.f z) ≠ 0 := by
    rw [G.evaluates]
    exact fun he ↦ hz (G.hi (he.trans (map_zero _).symm))
  have h₁ : G.f.range ≠ ⊥ := by
    intro he
    have hm : G.f z ∈ G.f.range := ⟨z,rfl⟩
    rw [he,Submodule.mem_bot] at hm
    exact h₀ (by rw [hm,map_zero])
  have h₂ : ∃ y, G.e y ≠ 0 := by
    by_contra! he
    have : G.e = 0 := LinearMap.ext he
    exact h₀ (by rw [this,LinearMap.rTensor_zero,LinearMap.zero_apply])
  apply irreducible_of_joint G.η G.hη Z
  apply G.lifts'.simple G.hf
  apply hs.grouped hl h G.lifts'.stable_range h₁ G.e G.parity G.compact G.lie h₂
  rintro _ ⟨v,rfl⟩
  exact ⟨G.evaluation v,(G.evaluates v).symm⟩

#print axioms Grouping.irreducible
end ClassicalFPP.SectionSeven.ParityTensor
