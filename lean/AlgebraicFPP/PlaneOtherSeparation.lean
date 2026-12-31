import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherCoordinates

/-! Separation of the unchanged factors and lifting their actions to the relative parabolic. -/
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
open OrdinaryGrading OrdinaryGrading.PairedLines Matrix LieAlgebra
open scoped Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {r : ℕ} {Θ : Matrix J J ℂ}
    {R : PairedLines (Fin r × Bool) J} {y z : Fin r → ℝ} {θ : ℂ}
    {V : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {T : Fin r → g} {U : Finset (Fin r)}

namespace PlaneCoordinates
variable (C : PlaneCoordinates A₀ V T R Θ θ y) (S : Signed R Θ 1)
    (hu : ∀ i ∈ U, Isolated y i)
    {ι : Type} (u : ι → Fin r)

include C hu

theorem orthogonal {X Y : g} (hx : X ∈ supported V R U) (hy : R.floorProj U * V Y = 0) :
    ⁅X,Y⁆ = 0 := by
  have e := (R.floor_commutes U hu (C.in_range Y).2).symm.trans hy
  apply C.faithful
  rw [LieHom.map_lie,map_zero,Ring.lie_def,sub_eq_zero]
  conv_lhs => lhs; rw [←C.right hu hx]
  conv_rhs => rhs; rw [←(supported_iff.mp hx)]
  rw [Matrix.mul_assoc,hy,Matrix.mul_zero,←Matrix.mul_assoc,e,Matrix.zero_mul]

include S

theorem decompose (X : g) : ∃ Y ∈ supported V R U,
    ∃ Z, X = Y + Z ∧ ∀ W ∈ supported V R U, ⁅W,Z⁆ = 0 := by
  obtain ⟨hs,hz⟩ := C.in_range X
  obtain ⟨Y,he⟩ := (C.range _).mpr
    ⟨R.floor_skew U hu hz S hs,R.floor_fine U hu hz y⟩
  refine ⟨Y,?_,X-Y,(add_sub_cancel _ _).symm,fun W hw ↦ C.orthogonal hu hw ?_⟩
  · rw [supported_iff,he,←Matrix.mul_assoc,R.floor_idem]
  rw [map_sub,he,Matrix.mul_sub,←Matrix.mul_assoc,R.floor_idem,sub_self]

theorem separate (ht : θ*θ = -1) (h : ∀ n, u n ∈ U) :
    SeparatePlanes A₀ (supported V R U) (T ∘ u) where
  member i := C.member (h i)
  separate := C.decompose S hu
  signs := C.signs hu S ht u h
  normal := C.normal hu

variable (F₀ : NormalizedData A₀ L₀) (T₁ : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (V₁ : m →ₗ⁅ℂ⁆ Matrix J J ℂ)

omit C in
theorem compatible
    (D : PlaneCoordinates A₀ V (fun i ↦ F₀.parabolicData.ambientPair.inclusion (T₁ i)) R Θ θ y)
    (ht : θ*θ = -1) (h : ∀ n, u n ∈ U)
    (hm : ∀ Y, ∃ W : F₀.parabolicData.parabolic, V W.val = V₁ Y ∧ F₀.parabolicData.projection W = Y) :
    Compatible F₀ (T₁ ∘ u) (supported V R U) (supported V₁ R U) := by
  refine ⟨fun n n' ↦ D.comm (u n) (u n'),D.signs hu S ht u h,?_⟩
  intro k Y hy
  obtain ⟨W,hw,hp⟩ := hm Y
  have hs : W.val ∈ supported V R U := by
    rw [supported_iff,hw]
    exact hy
  obtain ⟨Z,hz,he⟩ := D.normal hu k W.val hs
  exact ⟨Z,hz,W,he,hp⟩

#print axioms separate
#print axioms compatible
end PlaneCoordinates
end PlaneRotation
end ClassicalFPP.SectionSeven
