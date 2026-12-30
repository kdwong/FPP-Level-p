import AlgebraicFPP.SphericalInducedFamily
import AlgebraicFPP.SphericalInductionFamily

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 130000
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

variable [Nonempty T]
  (Γ : PairConjugation P) (K : CompactRealization A)
  (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
  (haxis : ∀ j : Fin (n+1), Γ.lie (L.symm (axis T j)) = L.symm (axis T j))
  (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)
  (ht : ∀ X, (ρ X).trace = X.trace)
  (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))
  (ν : Fin (n+1) → ℝ)

local notation "S₁" => simultaneousPresentation R (axes) Γ K hΓ haxis
local notation "d" => (Fintype.card T : ℝ) ^ 2
local notation "W" => Equiv.Perm (Fin (n+1))

/-- The ordinary series obtained from the simultaneous stabilizer of
the block projections and the character of the ordered block traces. -/
def orderedSeries (σ : W) : GK.{0} R.pair :=
  letI := axesLeviPresentation L (S₁)
  orderedPrincipal (P := P) (R := R) L (S₁) ρ ht hK ν σ

local notation "V" => orderedSeries L Γ K hΓ haxis ρ ht hK ν

def HasOrderedFamily (U₀ : Equiv.Perm (Fin (n+1)) → GK.{0} R.pair) : Prop :=
    ∃ M : Subgroup R.K,
      (∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j) ∧
      ∃ F : ∀ σ, CompactInduction R M (U₀ σ),
        ∀ σ (U : upperBlocks L) v, (F σ).value ((U₀ σ).lieAction U.val v) =
          normalizedExponent (d) ν σ (blockCharacter L U.val) * (F σ).value v

theorem ordered_family (hi : Function.Involutive ρ) :
    HasOrderedFamily (P := P) (R := R) L ν (V) := by
  unfold HasOrderedFamily orderedSeries
  exact ordered_compact_family (P := P) (R := R) (S₀ := axesLeviPresentation L (S₁))
    L (S₁) ⇑ρ ht hK ν (map_zero ρ) (map_neg ρ) hi

end ClassicalFPP.SectionNine.CompactInduction
