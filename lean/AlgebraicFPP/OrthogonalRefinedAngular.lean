import AlgebraicFPP.OrthogonalRefinedShifts
import AlgebraicFPP.OrthogonalIntervalSelection
import AlgebraicFPP.UnitaryAngularWeight

/-! The angular weight on a refined orthogonal Levi, with the
common scalar translation removed from the two unitary rows. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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

open SectionFour
variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (hm : R.Matches d r)
  {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (Q' : ProperThetaStableParabolic P B') (C' : BottomLayerCartan D Q')
  (ht : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)
  (hv : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C'.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))

include hα hβ hz hd hm ht hv

theorem refined_angular_weight (ω ξ ζ : Dual ℂ D.h)
    (hξ : ω = ξ + C.noncompactShift) (hζ : ω = ζ + C'.noncompactShift)
    (h₁ : ∀ i, (e₀).repr ω (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr ω (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (u : ℝ) (hw : d.lowestWeight = R.translatedWeight (e₀) ξ u)
    (j : Fin p ⊕ Fin q) :
    (e₀).repr ζ (R.inclusion j) = (d.angularWeight j : ℂ) - (u : ℂ) := by
  rw [← sub_eq_iff_eq_add.mpr hξ] at hw
  rw [← sub_eq_iff_eq_add.mpr hζ,map_sub,Finsupp.sub_apply]
  have hx := U.first hα hβ
  have hy := U.second hα hβ
  cases j with
  | inl i =>
    have h := d.angularWeight_top i
    rw [hw] at h
    simp only [GradedRows.translatedWeight,map_sub,Finsupp.sub_apply,h₁,
      intervalShift_top P hθ D Q C hD s hx hy U.y_nonneg ht] at h
    change (e₀).repr ω (.inl (R.top i)) -
      (e₀).repr C'.noncompactShift (.inl (R.top i)) = _
    rw [h₁,refined_shift_top P hθ D Q' C' hD s (R := R) U hα hβ hz hd hm hv]
    apply Complex.ext <;> simp at h ⊢ <;> linarith only [h]
  | inr i =>
    have h := d.angularWeight_bottom i
    rw [hw] at h
    simp only [GradedRows.translatedWeight,map_sub,Finsupp.sub_apply,h₂,
      intervalShift_bottom P hθ D Q C hD s hx hy U.x_nonneg ht] at h
    change (e₀).repr ω (.inr (R.bottom i)) -
      (e₀).repr C'.noncompactShift (.inr (R.bottom i)) = _
    rw [h₂,refined_shift_bottom P hθ D Q' C' hD s (R := R) U hα hβ hz hd hm hv]
    apply Complex.ext <;> simp at h ⊢ <;> linarith only [h]

end ClassicalFPP.SectionSix
