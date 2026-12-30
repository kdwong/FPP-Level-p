import ClassicalFPP.SectionEightAxisEvaluation
import ClassicalFPP.SectionEightAreaCoordinates

/-! Strict positivity of the trace on one of the coordinate planes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule

open CategoryTheory ABPTV Langlands.HarishChandra WithConv
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "I" => Fin (r+1)
local notation "A₀" i:arg => C.splitAxis hd i
variable [R : P.pairCoordinates.Presentation]
variable (γ : PairConjugation P.pairCoordinates) (Λ : Module.Dual ℂ (ℂ ⊗[ℝ] A))
  (hpos : ∀ a, a ≠ 0 → 0 < (Λ (γ.coordinate.equiv a * a)).re)
  {d : ℕ} {τ : Representation ℂ R.K (Fin d → ℂ)}
  (e : (Fin d → ℂ) ≃ₗ[ℂ] alternating (Index (r+1) δ))
  {M : HC.{0} R.pair} (F : CharacterCoefficient R M)
  (U : (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (hu : ∀ z v, F.value (U z v) = areaDual δ z (e v))

include hpos hu in
theorem area_norm_positive (o : I) :
    let f := fun k : Fin d ↦ F.normalizedCoefficient (planeMaps U o (Pi.single k 1))
    0 < ∑ k, (Λ (γ.coordinate.equiv (f k) * f k)).re := by
  let f := F.normalizedCoefficient.comp (planeMaps U o).toLinearMap
  have hn : ∃ k : Fin d, f (Pi.single k 1) ≠ 0 := by
    by_contra! h
    let v := e.symm (basic (axis o 0) (axis o 1))
    have he : v = ∑ k, v k • (Pi.single k 1 : Fin d → ℂ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    have hz : f v = 0 := by
      conv_lhs => rw [he]
      simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]
    have h₁ := F.scale_at 1 (planeMaps U o v)
    change F.character 1 * R.point 1 (f v) = _ at h₁
    rw [hz,map_zero,mul_zero,map_one,Module.End.one_apply,planeMaps,hu] at h₁
    unfold v at h₁
    rw [e.apply_symm_apply,areaDual_plane,Pi.single_eq_same] at h₁
    exact zero_ne_one h₁
  change 0 < ∑ k : Fin d,
    (Λ (γ.coordinate.equiv (f (Pi.single k 1)) * f (Pi.single k 1))).re
  obtain ⟨k,hk⟩ := hn
  refine Finset.sum_pos' ?_ ⟨k,Finset.mem_univ _,hpos _ hk⟩
  intro j _
  by_cases h : f (Pi.single j 1) = 0
  · simp [h]
  exact le_of_lt (hpos _ h)

end ClassicalFPP.SectionEight.StarCoordinates
