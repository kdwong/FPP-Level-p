import ClassicalFPP.SphericalActiveSpectrum
import AlgebraicFPP.SphericalBlockTrace
import ClassicalFPP.SymmetricSupportTrace
import ClassicalFPP.SphericalActiveSkewPart

/-! Parabolic trace in ordinary matrix coordinates. -/
noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable [FiniteDimensional ℂ l] [Nonempty T]
local notation "q" => nonnegativeAdjointSubalgebra (standardSplit L)
theorem split_parabolic_trace (X : q) :
    LinearMap.trace ℂ (q) (ad ℂ (q) X) =
      ∑ j : I, (((Fintype.card T : ℝ)^2 * (n - 2 * (j.val : ℝ)) : ℝ) : ℂ) *
          blockAverage (L X.val) j := by
  let φ := L.toLieHom.comp (q).incl
  have hi : Function.Injective φ := fun _ _ h ↦ Subtype.ext (L.injective h)
  refine trace_ad_blockUpper φ hi ?_ ?_ X
  · intro Y a b hab
    have hu : Y.val ∈ upperBlocks L := (split_parabolic L) ▸ Y.property
    exact hu a b (not_le.mpr hab)
  · intro a b h
    obtain ⟨Y,hY⟩ := L.surjective (Matrix.single a b 1)
    change L Y = Matrix.single a b 1 at hY
    refine ⟨⟨Y,?_⟩,hY⟩
    rw [split_parabolic]
    change L Y ∈ triangular n T
    intro i j hij
    rw [hY,Matrix.single_apply,if_neg]
    rintro ⟨rfl,rfl⟩
    exact hij h

theorem skew_blockAverage_zero (ρ : Small → Small) (ht : ∀ Z, (ρ Z).trace = Z.trace)
    (X : Full) (hx : Skew ρ X) (i : I) : blockAverage X i = 0 := by
  have he := ht (entry X i i)
  rw [hx i i,Matrix.trace_neg] at he
  have hz : Matrix.trace (entry X i i) = 0 := complex_eq_zero_of_eq_neg he.symm
  change Matrix.trace (entry X i i) / (Fintype.card T : ℂ) = 0
  rw [hz,zero_div]

theorem split_compact_trace (ρ : Small → Small) (ht : ∀ Z, (ρ Z).trace = Z.trace)
    (X : q) (hx : Skew ρ (L X.val)) :
    LinearMap.trace ℂ (q) (ad ℂ (q) X) = 0 := by
  rw [split_parabolic_trace L]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [skew_blockAverage_zero ρ ht _ hx i,mul_zero]

end ClassicalFPP.SectionNine.CompactInduction
