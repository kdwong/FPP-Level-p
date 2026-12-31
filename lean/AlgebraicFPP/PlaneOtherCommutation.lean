import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherSeparation
import AlgebraicFPP.PlaneEndSubset
import AlgebraicFPP.PlaneExchangeCentralizer

/-! Commutation of the unchanged factors with the two active compact algebras. -/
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

open PlaneEnd Axes

variable {I : Type} [Fintype I] {i k : Fin r}
    (C : PlaneCoordinates A₀ V T R Θ θ y) (hu : ∀ n ∈ U, Isolated y n)

private theorem outside {p q : J}
    (hp : ∀ n ∈ U, ∀ b, R.u (n,b) ≠ p ∧ R.v (n,b) ≠ p)
    (hq : ∀ n ∈ U, ∀ b, R.u (n,b) ≠ q ∧ R.v (n,b) ≠ q) :
    R.floorProj U * skewUnit p q = 0 := by
  rw [floorProj,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [R.block_square]
  simp [Matrix.add_mul,skewUnit,Matrix.mul_sub,matrix_unit_prod,fun b ↦ (hp n hn b).1,
    fun b ↦ (hq n hn b).1,fun b ↦ (hp n hn b).2,fun b ↦ (hq n hn b).2]

include C hu
theorem even_end {Z X : g} (hz : Z ∈ supported V R U) (hi : i ∉ U)
    (he : V X = skewUnit (R.u (i,true)) (R.u (i,false))) : ⁅Z,X⁆ = 0 := by
  apply C.orthogonal hu hz
  rw [he]
  have h (a : Bool) (n : Fin r) (hn : n ∈ U) (b : Bool) :
      R.u (n,b) ≠ R.u (i,a) ∧ R.v (n,b) ≠ R.u (i,a) :=
    ⟨fun e ↦ ne_of_mem_of_not_mem hn hi (Prod.mk.inj (R.u.injective e)).1,(R.disjoint _ _).symm⟩
  exact outside (h true) (h false)

theorem odd_end (e : PairedAxes r I) (odd : I ↪ J)
    (he : ∀ k, odd (e k) = R.v k) (hdis : ∀ k t, R.u k ≠ odd t)
    {Z X : g} (hz : Z ∈ supported V R U) (hi : i ∉ U)
    {s t : I} (hs : s ∈ endAxes e i) (ht : t ∈ endAxes e i)
    (hk : V X = skewUnit (odd t) (odd s)) : ⁅Z,X⁆ = 0 := by
  apply C.orthogonal hu hz
  rw [hk]
  have h (a : I) (ha : a ∈ endAxes e i) (n : Fin r) (hn : n ∈ U) (b : Bool) :
      R.u (n,b) ≠ odd a ∧ R.v (n,b) ≠ odd a := by
    refine ⟨hdis _ _,?_⟩
    rw [←he]
    exact fun eq ↦ (endAxes_spec e i).mp ha n (ne_of_mem_of_not_mem hn hi) b (odd.injective eq)
  exact outside (h t ht) (h s hs)

theorem exchange_other {Z : g} (hz : Z ∈ supported V R U)
    {z : Fin r → ℝ} (h : ∀ n ∈ U, z n = 0) :
    R.grade z * V Z = 0 ∧ V Z * R.grade z = 0 := by
  obtain ⟨e,e'⟩ := R.floor_complement U h
  constructor
  · rw [←supported_iff.mp hz,←Matrix.mul_assoc,e',Matrix.zero_mul]
  rw [←C.right hu hz,Matrix.mul_assoc,e,Matrix.mul_zero]

#print axioms even_end
#print axioms odd_end
#print axioms exchange_other
end PlaneRotation
end ClassicalFPP.SectionSeven
