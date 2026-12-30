import AlgebraicFPP.SphericalSplitData
import AlgebraicFPP.SphericalExponentSum
import ClassicalFPP.OrdinaryLineLift
import ClassicalFPP.PairTrivialCoefficients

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

local notation "Sπ" => orderedSplitData L S ρ ht hK
local notation "Z" => Representations.trivialCoefficients (G) (ModuleCat.of ℂ ℂ)
local notation "e₀" => (LinearEquiv.refl ℂ ℂ)
local notation "d" => (Fintype.card T : ℝ) ^ 2
variable (ν : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1)))
local notation "χ" => OrdinaryInduction.SplitData.character (Sπ) (orderedWeight ν σ)

theorem ordered_character (X : q) :
    (χ).differential X = orderedWeight ν σ (blockCharacter L X.val) :=
  (Sπ).differential (orderedWeight ν σ) X

theorem ordered_trace (X : q) :
    (N).halfDensity.differential X =
      (1/2 : ℂ) * ∑ i : I, (((d) * (n - 2 * (i.val : ℝ)) : ℝ) : ℂ) *
        blockCharacter L X.val i := by
  rw [ordered_halfDensity,split_parabolic_trace]
  rfl

/-- The infinitesimal exponent on the normalized inducing line is the
ordered continuous parameter plus the half-sum of positive restricted roots. -/
theorem ordered_exponent (X : q) :
    (N).lineExponent (Z) (e₀) (χ) X =
      normalizedExponent (d) ν σ (blockCharacter L X.val) := by
  rw [OrdinaryInduction.NormalizedData.lineExponent,OrdinaryInduction.NormalizedData.fixedExponent]
  change (0 : ℂ) + (N).halfDensity.differential X + (χ).differential X = _
  rw [zero_add,ordered_trace,ordered_character,exponent_sum]

end ClassicalFPP.SectionNine.CompactInduction
