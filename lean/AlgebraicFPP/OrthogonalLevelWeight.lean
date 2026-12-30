import SharedGK.Modules.Basic
import AlgebraicFPP.IntervalShift
import AlgebraicFPP.PositivePlaneCounts
import AlgebraicFPP.PlaneComponent

/-! The compact highest weight of the selected inducing module on each positive fibre. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)
local notation "L" => compactRowWeight (Fin ε) (Fin a)
local notation "R" => compactRowWeight (Fin δ) (Fin b)
local notation "Idx" => Fin a ⊕ Fin b



open PositivePlane
open private single_left from AlgebraicFPP.IntervalShift
open private single_right from AlgebraicFPP.IntervalShift

variable {α : Weight a} {β : Weight b} {t : ℝ}
local notation "c₁" => rowContent α β ε δ t
local notation "c₂" => rowContent β α δ ε t
local notation "C₀" => compactPlaneContent α β ε δ t

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem signature_level_weight (μ ζ : Dual ℂ D.h)
    (hμ : μ = ζ + (show Dual ℂ D.h from C.noncompactShift))
    (h₁ : ∀ i, (e₀).repr μ (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr μ (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hg : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
    (i : Idx) (hi : 0 < (C₀) i) :
    ζ (planeAxes (e₀) i) = levelWeight α β ε δ t i := by
  have hx (i : Fin a) : 0 ≤ (c₁) i := compactPlaneContent_nonneg α β ε δ t (.inl i)
  have hy (j : Fin b) : 0 ≤ (c₂) j := compactPlaneContent_nonneg α β ε δ t (.inr j)
  have hz : ζ = μ - C.noncompactShift := (sub_eq_iff_eq_add.mpr hμ).symm
  rw [planeAxes_apply,hz,map_sub,Finsupp.sub_apply]
  cases i with
  | inl i =>
    change 0 < (c₁) i at hi
    rw [levelWeight_left α β ε δ t i rfl hi,h₁]
    refine congrArg (fun z : ℂ ↦ (((α i : ℝ) + t : ℝ) : ℂ) - z) ?_
    rw [orientedElement_coordinate P hθ D hD s C.noncompactShift (.inl i),
      single_left,oriented_trace P hθ D Q C hD s (c₁) (c₂) hg,
      rectangle_real_positive_first_plane (c₁) (c₂) hy i hi 1,Fintype.card_fin,
      Complex.ofReal_one,mul_one]
    rfl
  | inr i =>
    change 0 < (c₂) i at hi
    refine (congrArg (fun t : ℂ ↦ t - _) (h₂ i)).trans (Eq.trans ?_
      (levelWeight_right α β ε δ t i rfl hi).symm)
    refine congrArg (fun z : ℂ ↦ (((β i : ℝ) + t : ℝ) : ℂ) - z) ?_
    rw [orientedElement_coordinate P hθ D hD s C.noncompactShift (.inr i),
      single_right,oriented_trace P hθ D Q C hD s (c₁) (c₂) hg,
      rectangle_real_positive_second_plane (c₁) hx (c₂) i hi 1,Fintype.card_fin,
      Complex.ofReal_one,mul_one]
    rfl

end ClassicalFPP.SectionSix
