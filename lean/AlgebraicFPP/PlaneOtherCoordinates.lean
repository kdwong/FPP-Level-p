import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherProjection
import AlgebraicFPP.PlaneOtherEvaluation

/-! Invariance under the full compact group of the unchanged plane summands. -/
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
    {A₀ : GKCoordinates A g}  {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


namespace PlaneRotation
open OrdinaryGrading OrdinaryGrading.PairedLines Matrix LieAlgebra
open scoped Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {r : ℕ} {Θ : Matrix J J ℂ}
    {R : PairedLines (Fin r × Bool) J} {y z : Fin r → ℝ} {θ : ℂ}
    {V : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {T : Fin r → g} {U : Finset (Fin r)}

def supported (V : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (R : PairedLines (Fin r × Bool) J)
    (U : Finset (Fin r)) : Submodule ℂ g where
  carrier := {X | R.floorProj U * V X = V X}
  add_mem' := by
    intro X Y hX hY
    change R.floorProj U * V X = _ at hX
    change R.floorProj U * V Y = _ at hY
    change R.floorProj U * V _ = _
    rw [map_add,Matrix.mul_add,hX,hY]
  zero_mem' := by simp
  smul_mem' := by
    intro c X hx
    change R.floorProj U * V X = _ at hx
    change R.floorProj U * V _ = _
    rw [map_smul,Matrix.mul_smul,hx]

theorem supported_iff {X : g} : X ∈ supported V R U ↔ R.floorProj U * V X = V X := Iff.rfl

structure PlaneCoordinates (A₀ : GKCoordinates A g) (V : g →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (T : Fin r → g) (R : PairedLines (Fin r × Bool) J)
    (Θ : Matrix J J ℂ) (θ : ℂ) (y : Fin r → ℝ) : Prop where
  faithful : Function.Injective V
  range : ∀ Y, (∃ X, V X = Y) ↔ Y ∈ skewAdjointMatricesLieSubalgebra Θ ∧ ⁅R.grade y,Y⁆ = 0
  adjoint : ∀ k : A →ₐ[ℂ] ℂ, ∃ N : (Matrix J J ℂ)ˣ, ⁅R.grade y,N.val⁆ = 0 ∧
    ∀ X, V (atPoint k A₀.adjoint X) * N.val = N.val * V X
  rotation : ∀ i, V (T i) = θ • R.circle i
  compact : ∀ k : A →ₐ[ℂ] ℂ, ∀ i, (V (atPoint k A₀.adjoint (T i)))ᵀ = -V (atPoint k A₀.adjoint (T i))

namespace PlaneCoordinates
variable (C : PlaneCoordinates A₀ V T R Θ θ y) (hu : ∀ i ∈ U, Isolated y i)
include C

theorem in_range (X : g) : V X ∈ skewAdjointMatricesLieSubalgebra Θ ∧ ⁅R.grade y,V X⁆ = 0 :=
  (C.range _).mp ⟨X,rfl⟩

theorem member {i : Fin r} (hi : i ∈ U) : T i ∈ supported V R U := by
  rw [supported_iff,C.rotation,Matrix.mul_smul,R.floor_circle U hi]

theorem comm (i k : Fin r) : ⁅T i,T k⁆ = 0 := by
  by_cases h : i = k
  · subst k; exact lie_self _
  apply C.faithful
  rw [LieHom.map_lie,map_zero,C.rotation,C.rotation,Ring.lie_def,sub_eq_zero,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul]
  have dis {i k : Fin r} (h : i ≠ k) : R.circle i * R.circle k = 0 := by
    rw [←R.circle_support k,←Matrix.mul_assoc,←Matrix.mul_assoc,
      (R.circle_disjoint h.symm).2,Matrix.zero_mul,Matrix.zero_mul]
  rw [dis h,dis (Ne.symm h)]

include hu

theorem right {X : g} (hx : X ∈ supported V R U) : V X * R.floorProj U = V X :=
  (R.floor_commutes U hu (C.in_range X).2).symm.trans hx

theorem normal (k : A →ₐ[ℂ] ℂ) (X : g) (hx : X ∈ supported V R U) :
    ∃ Y ∈ supported V R U, atPoint k A₀.adjoint Y = X := by
  let a := WithConv.toConv k
  refine ⟨atPoint (a⁻¹).ofConv A₀.adjoint X,?_,?_⟩
  · obtain ⟨N,hn,he⟩ := C.adjoint (a⁻¹).ofConv
    rw [supported_iff] at hx ⊢
    apply (show Function.Injective (fun Z : Matrix J J ℂ ↦ Z * N.val) by
      intro X Y eq
      simpa only [Matrix.mul_assoc,show N.val * N.inv = 1 from N.val_inv,Matrix.mul_one] using
        congrArg (fun Z ↦ Z * N.inv) eq)
    dsimp only
    rw [Matrix.mul_assoc,he,←Matrix.mul_assoc,R.floor_commutes U hu hn,Matrix.mul_assoc,hx]
  exact (atPoint_convMul A₀.adjoint a a⁻¹ X).symm.trans
    (by rw [mul_inv_cancel,atPoint_convOne])

theorem signs (S : Signed R Θ 1) (ht : θ*θ = -1) {ι : Type} (u : ι → Fin r)
    (h : ∀ n, u n ∈ U) (k : A →ₐ[ℂ] ℂ) :
    ∃ a : ι → ℤˣ, ∀ i, atPoint k A₀.adjoint (T (u i)) = ((a i).val:ℂ) • T (u i) := by
  obtain ⟨N,hn,he⟩ := C.adjoint k
  refine Classical.axiomOfChoice (r := fun i (a : ℤˣ) ↦ atPoint k A₀.adjoint (T (u i)) = (a.val:ℂ) • T (u i)) ?_
  intro i
  have hc := he (T (u i))
  rw [C.rotation] at hc
  obtain ⟨a,ha⟩ := R.signed_circle S _ ht N (R.isolated_commutes (hu _ (h i)) _ hn)
    (C.in_range _).1 (C.compact k _) hc
  refine ⟨a,C.faithful ?_⟩
  rw [map_smul,C.rotation,ha]

#print axioms signs
#print axioms normal
end PlaneCoordinates
end PlaneRotation
end ClassicalFPP.SectionSeven
