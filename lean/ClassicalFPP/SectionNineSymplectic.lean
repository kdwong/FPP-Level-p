import ClassicalFPP.SectionNineCompactCoordinates
import ClassicalFPP.MaximalWeightNeighbor
import ClassicalFPP.SectionNineShortRoots
import ClassicalFPP.SectionSixRealWeightCoordinates

/-! The compact tensor product for the quaternionic general linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open Rows
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}

open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀

namespace Coordinates
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (C : Coordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  {δ : CompactType A₀} (hδ : D.IsHighestWeight δ (weight C.q (row μ)))
include hA hconn hδ

theorem short_neighbor {τ : Fin n → ℕ} {v : Fin n → ℝ}
    (hv : Short v) (hτ : Antitone τ) (he : row τ = row μ + v) :
    ∃ θ, D.IsHighestWeight θ (weight C.q (row τ)) ∧ D.IsNeighbor δ θ := by
  rw [he, map_add]
  apply D.maximalWeight_neighbor hA hconn δ hδ (C.vector v hv) (diag C.q) v (weight_real C.q v)
  · intro α hα
    obtain ⟨a,ha,hr,hc⟩ := C.roots α hα
    refine ⟨a, ha.norm_pos, fun x ↦ ?_,?_⟩
    · change ((α.1.toLinear : Module.Dual ℂ D.h) _).re = _
      rw [hr,weight_real]
    rw [hc, ← mul_add, ← add_dotProduct, ← he]
    exact mul_nonneg (by norm_num) (ha.pairing hτ)
  intro x t w hp hn hw
  rw [hv.norm]
  rcases C.spectrum x t w hp hn hw with hz|⟨b,hb,h⟩
  · rw [hz,mul_zero]
    exact add_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  rw [h]
  exact hb.bound x

theorem complex_neighbor (h : Block μ i j) :
    ∃ θ, D.IsHighestWeight θ (weight C.q (row (move μ i j))) ∧ D.IsNeighbor δ θ :=
  C.short_neighbor hA hconn hδ (.diff i j h.lt.ne) h.dominant (move_eq h)

theorem residual_neighbor (h : Residual μ i j) :
    ∃ θ, D.IsHighestWeight θ (weight C.q (row (insertTwo μ i j))) ∧ D.IsNeighbor δ θ :=
  C.short_neighbor hA hconn hδ (.sum i j h.lt.ne) h.dominant (insert_eq μ i j)

end Coordinates
end TypeC
end ClassicalFPP.SectionNine
