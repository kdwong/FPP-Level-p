import AlgebraicFPP.SphericalNormalizedData
import AlgebraicFPP.SphericalProjectionAdjoint
import ClassicalFPP.OrdinarySplitCharacterFromInvariantProjection
import AlgebraicFPP.OrdinaryImageGroup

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

variable (S : (compactPullback P (familyRestriction P.adjoint (fun i : Fin (n+1) ↦ L.symm (axis T i)))).Presentation)
local notation "hH" => axes_fix_split (P := P) L
local notation "G" => ReductiveGrading.leviPair (O) S (H) (hH)
local notation "Q" => ReductiveGrading.parabolicPair (O) S (H) (hH)
local notation "r" => compactPullbackMap P (r₀)

variable [Nonempty T]
  [S₀ : (ReductiveGrading.leviPair (compactPullback P (familyRestriction P.adjoint (fun i : Fin (n+1) ↦ L.symm (axis T i)))) S (standardSplit L)
    (axes_fix_split (P := P) L)).Presentation]
  (ρ : Matrix T T ℂ → Matrix T T ℂ)
  (ht : ∀ Z, (ρ Z).trace = Z.trace)
  (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))

local notation "N" => orderedInduction L S ρ ht hK

/-- The split-Cartan projection, and the full family of continuous
characters of the ordered parabolic with trivial compact part. -/
def orderedSplitData : OrdinaryInduction.SplitData (N) (I → ℂ) :=
  OrdinaryInduction.splitDataOfInvariantProjection (N) (splitProjection L)
    (splitProjection_surjective L) (splitProjection_bracket L)
    (splitProjection_adjoint L S)
    (fun v ↦ splitProjection_skew L ρ ht _ ((hK _).mp
      ⟨coordinateTangentMap (r₀) v,rfl⟩))

theorem mem_ordered_compact (k : R.K) :
    k ∈ (N).inducingCompact ↔ ∀ i, matrixAdjoint R L k (axis T i) = axis T i := by
  rw [OrdinaryInduction.NormalizedData.mem_inducingCompact]
  have h : atPoint (R.point k) P.adjoint = R.pair.adjoint k := R.adjoint k
  simp only [matrixAdjoint_fixed,← h]
  exact (exists_congr fun p : (D) →ₐ[ℂ] ℂ ↦ eq_comm).trans
    (familyRestriction_points P.adjoint (axes) (R.point k))

end ClassicalFPP.SectionNine.CompactInduction
