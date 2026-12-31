import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStabilizerAction

/-! The simultaneous orthogonal coordinates on the centralizers of all the gradings. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H

open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}

structure OrthogonalPlanes (F : SplitMatrices P r J) (R : PairedLines (Fin r × Bool) J)
    (Q : Matrix J J ℂ) : Prop where
  signed : Nonempty (Signed R Q 1)
  range : ∀ Y, (∃ X, F.L X = Y) ↔ Y ∈ skewAdjointMatricesLieSubalgebra Q
  compact : ∀ X, X ∈ P.k ↔ (F.L X)ᵀ = - F.L X
  grade : ∀ y, F.L (F.H y) = R.grade y

namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (y : Fin r → ℝ)

local notation "H" => F.H y
local notation "L" => F.L.comp (Z (H)).incl

include W

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
theorem lies {Y : Matrix J J ℂ} (X : G) (h : F.L X = Y) :
    X ∈ Z (H) ↔ ⁅R.grade y,Y⁆ = 0 := by
  rw [←h,←W.grade,←LieHom.map_lie,←map_zero F.L,F.faithful.eq_iff]
  rfl

theorem image (Y : Matrix J J ℂ) :
    (∃ X, (L) X = Y) ↔ Y ∈ skewAdjointMatricesLieSubalgebra Q ∧ ⁅R.grade y,Y⁆ = 0 := by
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨(W.range _).mp ⟨X.val,rfl⟩,(W.lies y X.val rfl).mp X.property⟩
  rintro ⟨h,h'⟩
  obtain ⟨X,rfl⟩ := (W.range _).mpr h
  exact ⟨⟨X,(W.lies y X rfl).mpr h'⟩,rfl⟩

theorem compact_range (X : Z (H)) :
    X ∈ (M (H)).inclusion.range ↔ ((L) X)ᵀ = - (L) X :=
  (tangent_at_stabilizer (P := P) (H) X).trans (W.compact X.val)

theorem conjugates (k : (B (H)) →ₐ[ℂ] ℂ) :
    ∃ N : (Matrix J J ℂ)ˣ, ⁅R.grade y,N.val⁆ = 0 ∧
      ∀ X, (L) (atPoint k (M (H)).adjoint X) * N.val = N.val * (L) X := by
  obtain ⟨N,hn⟩ := F.adjoint (k.comp (u (H)).toAlgHom)
  refine ⟨N,?_,fun X ↦ ?_⟩
  · have he := hn (H)
    rw [stabilizer_point P (H) k,W.grade] at he
    rw [Ring.lie_def,sub_eq_zero]
    exact he
  change F.L (atPoint k (M (H)).adjoint X).val * N.val = N.val * F.L X.val
  rw [value_at_stabilizer,hn]

variable [P.pairCoordinates.Presentation]

theorem coordinates (h : CartanEquivariant P) {θ : ℂ} {T : Fin r → (Z (F.H y))}
    (ht : ∀ i, F.L (T i).val = θ • R.circle i) :
    PlaneCoordinates (M (H)) (L) T R Q θ y := by
  refine ⟨fun X Y h ↦ Subtype.ext (F.faithful h),W.image y,W.conjugates y,ht,?_⟩
  intro k i
  apply (W.compact (atPoint k (M (H)).adjoint (T i)).val).mp
  rw [value_at_stabilizer]
  apply cartan_preserves_compact h
  rw [W.compact,ht,transpose_smul]
  have hc : (R.circle i)ᵀ = -R.circle i := by
    simp [circle,skewUnit] <;> abel
  rw [hc,smul_neg]

#print axioms coordinates
#print axioms compact_range
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
