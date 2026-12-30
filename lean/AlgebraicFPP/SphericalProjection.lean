import ClassicalFPP.SphericalActiveParabolicDiagonal
import AlgebraicFPP.SphericalLeviPair

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra ABPTV RationalComodule ReductiveGrading

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] [FiniteDimensional ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

local notation "axes" => fun i : Fin (n+1) ↦ L.symm (axis T i)
local notation "D" => familyStabilizer P.adjoint (axes)
local notation "r₀" => familyRestriction P.adjoint (axes)
local notation "O" => compactPullback P (r₀)
local notation "H" => standardSplit L
local notation "q" => nonnegativeAdjointSubalgebra (H)


/-- The split parameter of the upper parabolic is evaluated on the
normalized traces of its diagonal blocks. -/
def splitProjection : (q) →ₗ[ℂ] (I → ℂ) :=
  (blockCharacter L).comp (q).incl.toLinearMap

theorem splitProjection_apply (X : q) :
    splitProjection L X = ActiveBlock.diagonal (L X.val) := rfl

theorem splitProjection_surjective [Nonempty T] :
    Function.Surjective (splitProjection L) := by
  intro a
  let Z := L.symm (scalarBlocks T a)
  have h : Z ∈ (q) := by
    rw [split_parabolic]
    change L Z ∈ triangular n T
    rw [show L Z = scalarBlocks T a from L.apply_symm_apply _]
    exact scalarBlocks_upper a
  refine ⟨⟨Z,h⟩,?_⟩
  change ActiveBlock.diagonal (L (L.symm (scalarBlocks T a))) = _
  rw [L.apply_symm_apply,diagonal_scalarBlocks]

theorem splitProjection_bracket (X Y : q) :
    splitProjection L ⁅X,Y⁆ = 0 := by
  have h (Z : q) : L Z.val ∈ triangular n T := by
    have he : (Z : l) ∈ upperBlocks L := (split_parabolic L) ▸ Z.property
    exact he
  change ActiveBlock.diagonal (L ⁅X.val,Y.val⁆) = _
  rw [L.map_lie]
  exact diagonal_bracket (h X) (h Y)

theorem splitProjection_skew [Nonempty T] (ρ : Small → Small) (ht : ∀ Z, (ρ Z).trace = Z.trace)
    (X : q) (hX : Skew ρ (L X.val)) : splitProjection L X = 0 := by
  funext i
  exact skew_blockAverage_zero ρ ht _ hX i

end ClassicalFPP.SectionNine.CompactInduction
