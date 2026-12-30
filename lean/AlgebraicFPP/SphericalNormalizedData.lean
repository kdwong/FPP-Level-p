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

/-- Normalized induction for the general linear group with ordered
real or quaternionic blocks. The normalizing trace is computed on the
nilradical of this parabolic. -/
def orderedInduction : OrdinaryInduction.NormalizedData P (G) :=
  ReductiveGrading.normalized (O) S (H) (hH) (split_span L) (split_real L) (r)
    (split_levi_trace L) (axes_compact_trace L S ρ ht hK)

local notation "N" => orderedInduction L S ρ ht hK

theorem ordered_parabolic : (N).parabolicData.parabolic = upperBlocks L :=
  split_parabolic L

theorem ordered_halfDensity (X : q) :
    (N).halfDensity.differential X =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (q) (ad ℂ (q) X) :=
  ReductiveGrading.normalized_halfTrace (O) S (H) (hH) (split_span L) (split_real L) (r)
    (split_levi_trace L) (axes_compact_trace L S ρ ht hK) X

theorem ordered_radical : LinearMap.range (N).parabolicData.radicalEmbedding =
    (adjointGradingRadical (H)).toSubmodule :=
  ReductiveGrading.radical_range (O) S (H) (hH) (split_span L) (split_real L) (r)

theorem ordered_projection_surjective : Function.Surjective (N).parabolicData.projection := by
  intro X
  let i := LieSubalgebra.inclusion (adjointCentralizer_le_nonnegative (H))
  exact ⟨i X,adjointGradingLeviProjection_left (H) (split_span L) (split_real L) X⟩

end ClassicalFPP.SectionNine.CompactInduction
