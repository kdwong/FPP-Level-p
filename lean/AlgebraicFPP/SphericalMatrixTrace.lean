import AlgebraicFPP.SphericalMatrixSplitting
import ClassicalFPP.MatrixSupportTrace

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I


namespace CompactInduction
open ActiveBlock CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Small" => Matrix T T ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ
variable (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))
    (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (h₀ : ρ 0 = 0) (hn : ∀ X, ρ (-X) = -ρ X) (hi : Function.Involutive ρ)
    (hK : ∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z))

open scoped Matrix
variable [FiniteDimensional ℂ l]

include L in
/-- The adjoint action on a full matrix algebra has trace zero. -/
theorem matrix_ad_trace (Z : l) :
    LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Z) = 0 := by
  rw [trace_ad_of_matrix_support L.toLieHom L.injective (fun _ _ ↦ True)
    (fun _ _ _ h ↦ (h trivial).elim) (fun _ _ _ ↦ L.surjective _) Z]
  simp only [if_true, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

include h₀ hn hi hK in
/-- The restricted root trace is realized by differentiation along the
compact directions for either block decomposition. -/
theorem matrix_trace_coordinates (hstar : ∀ X, ρ Xᴴ = (ρ X)ᴴ) :
    Nonempty (TraceCoordinates P (upperBlocks L)) := by
  let F := L.toLinearEquiv.toLinearMap.comp P.inclusion.range.toSubmodule.subtype
  refine traceCoordinates_of_matrix P _ (matrix_compact_span L ρ h₀ hn hi hK)
    (matrix_ad_trace L) F (fun _ _ h ↦ Subtype.ext (L.injective h)) ?_ ?_
  · intro X Y
    exact (L.map_lie X.val Y.val).trans (Ring.lie_def _ _)
  intro X
  let U := L.symm (L X.val)ᴴ
  have hu : L U = (L X.val)ᴴ := L.apply_symm_apply _
  have hs : Skew ρ (L X.val) := (hK X.val).mp X.property
  have hm : U ∈ P.inclusion.range := by
    rw [hK,hu]
    exact Skew.star ρ hstar hs
  refine ⟨⟨U,hm⟩,hu,fun hx ↦ ?_⟩
  change L U ∈ triangular n T
  rw [hu]
  exact Skew.star_upper ρ h₀ hs hx

end CompactInduction
end SectionNine
end ClassicalFPP
