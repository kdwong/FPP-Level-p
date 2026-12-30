import AlgebraicFPP.PositivePlaneCounts
import AlgebraicFPP.OrthogonalRadicalLevel
import AlgebraicFPP.OrthogonalGradeSpectrum

/-! The centre of an orthogonal level and the trace of its ambient radical. -/

noncomputable section
open scoped Classical TensorProduct
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SymplecticSum ClassicalFPP.SectionFive
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ClassicalFPP.SectionSix.PositivePlane

variable {a b : ℕ} (α : SectionSix.Weight a) (β : SectionSix.Weight b) (ε δ : ℕ) (t : ℝ)
local notation "α₁" => raised α ε
local notation "β₁" => raised β δ
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "C₁" => Rows.labels (α₁) (β₁)
local notation "u₁" => offset ε δ t
local notation "r₁" => correction ε δ t
local notation "Ix" => Fin a ⊕ Fin b

local notation "C₂" => fullPlaneContent α β ε δ t

def levelCentre (x : ℝ) : ℝ := Rows.centre (α₁) (β₁) (x+(u₁)) + (r₁)

theorem full_nonnegative (i : FullIndex a b ε δ) : 0 ≤ (C₂) i := by
  cases i with
  | inl i => exact compactPlaneContent_nonneg α β ε δ t i
  | inr _ => exact le_rfl

theorem full_trace {x : ℝ} (hx : 0 < x) :
    levelTrace (C₂) x =
      2 * ((lower (C₀) x : ℂ) + (ε * δ : ℕ)) + equal (C₀) x - 1 := by
  have hl : lower (C₂) x = lower (C₀) x + ε*δ := by
    rw [lower_sum]
    simp [fullPlaneContent,lower,Function.comp_def,hx,Fintype.card_prod] <;> rfl
  have he : equal (C₂) x = equal (C₀) x := by
    rw [equal_sum]
    simp [fullPlaneContent,equal,Function.comp_def,hx.ne] <;> rfl
  unfold levelTrace
  simp only [fun i ↦ abs_of_nonneg (full_nonnegative α β ε δ t i)]
  change 2 * (lower (C₂) x : ℂ) + equal (C₂) x - 1 = _
  rw [hl,he,Nat.cast_add]

variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}

theorem restore_centre (e : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
    (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((ε + δ) % 2)) e)
    (hg : ∀ i, (e i Q.grading).re = (C₂) i)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (i : Ix) (hi : 0 < (C₀) i) :
    (e.repr Q.rhoU (.inl i)).re = (C₀) i - levelCentre α β ε δ t ((C₀) i) := by
  have h := positive_radical_level _ e he (C₂) hg (.inl i) hi rfl
  rw [two_smul,map_add,Finsupp.add_apply,full_trace α β ε δ t hi] at h
  have hax := axes_parity ε δ hε hδ
  have heq : e.repr Q.rhoU (.inl i) =
      (↑((C₀) i - levelCentre α β ε δ t ((C₀) i)) : ℂ) := by
    rw [levelCentre,centre_count α β ε δ t hi]
    push_cast at h hax ⊢
    linear_combination (h + hax) / 2
  rw [heq,Complex.ofReal_re]

end ClassicalFPP.SectionSix.PositivePlane
