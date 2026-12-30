import AlgebraicFPP.SphericalInductionFamily

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 190000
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


local notation "d" => (Fintype.card T : ℝ) ^ 2
variable (ν : Fin (n+1) → ℝ)
local notation "V" => orderedPrincipal (P := P) (R := R) (S₀ := S₀) L S ρ ht hK ν

/-- All orders of the continuous parameter use the same compact quotient. -/
theorem ordered_compact_family (h₀ : ρ 0 = 0) (hn : ∀ X, ρ (-X) = -ρ X)
    (hi : Function.Involutive ρ) :
    ∃ M : Subgroup R.K,
      (∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j) ∧
      ∃ F : ∀ σ, CompactInduction R M ((V) σ),
        ∀ σ (U : upperBlocks L) v, (F σ).value (((V) σ).lieAction U.val v) =
          normalizedExponent (d) ν σ (blockCharacter L U.val) * (F σ).value v := by
  refine ⟨(N).inducingCompact,?_,?_⟩
  · exact fun k hk ↦ (mem_ordered_compact (P := P) (R := R) L S ρ ht hK k).mp hk
  · have h := fun σ ↦ ordered_realization (P := P) (R := R) (S₀ := S₀) L S ρ ht hK ν σ h₀ hn hi
    exact ⟨fun σ ↦ Classical.choose (h σ),fun σ ↦ Classical.choose_spec (h σ)⟩

end ClassicalFPP.SectionNine.CompactInduction
