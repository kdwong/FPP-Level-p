import AlgebraicFPP.SphericalPrincipalLine
import AlgebraicFPP.SphericalExponentCriterion
import AlgebraicFPP.OrdinarySphericalExponent
import AlgebraicFPP.SphericalContinuousParameter
import AlgebraicFPP.SphericalInducedFunctions
import AlgebraicFPP.SphericalTrivialFibre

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

local notation "N" => orderedInduction (P := P) (R := R) L S ρ ht hK

local notation "Sπ" => orderedSplitData (P := P) (R := R) L S ρ ht hK
local notation "Z" => Representations.trivialCoefficients (G) (ModuleCat.of ℂ ℂ)
local notation "e₀" => (LinearEquiv.refl ℂ ℂ)
local notation "d" => (Fintype.card T : ℝ) ^ 2
variable (ν : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1)))
local notation "χ" => OrdinaryInduction.SplitData.character (Sπ) (orderedWeight ν σ)

/-- The normalized ordinary induction of the prescribed real powers of
the reduced norms, in the order specified by the permutation. -/
def orderedPrincipal : GK.{0} R.pair :=
  OrdinaryInduction.NormalizedData.sphericalLine (P := P) (R := R) (L := G) (T := S₀)
    (N) (Sπ) (orderedWeight ν σ)

local notation "Vσ" => orderedPrincipal (P := P) (R := R) L S ρ ht hK ν σ

set_option maxHeartbeats 140000 in
theorem ordered_realization (h₀ : ρ 0 = 0) (hn : ∀ X, ρ (-X) = -ρ X)
    (hi : Function.Involutive ρ) :
    HasExponent (N).inducingCompact (upperBlocks L)
      (fun X ↦ normalizedExponent (d) ν σ (blockCharacter L X)) (Vσ) := by
  have ht₁ := split_compact_span (P := P) L ρ h₀ hn hi hK
  have ht₂ := axes_parabolic_intersection (P := P) (R := R) L S ρ h₀ hK
  have ht₃ := ordered_exponent (P := P) (R := R) L S ρ ht hK ν σ
  exact OrdinaryInduction.NormalizedData.sphericalLine_exponent
    (P := P) (R := R) (L := G) (T := S₀) (N) (Sπ) (orderedWeight ν σ)
    ht₁ ht₂ (upperBlocks L) (split_parabolic L)
    (fun X ↦ normalizedExponent (d) ν σ (blockCharacter L X)) ht₃

end ClassicalFPP.SectionNine.CompactInduction
