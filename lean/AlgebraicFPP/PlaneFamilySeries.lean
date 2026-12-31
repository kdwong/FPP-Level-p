import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPlaneSeries

/-! Lifting an ordinary family from its value at the origin. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix

open Langlands.HarishChandra
variable {n k : ℕ} {α : Weight n} {β : Weight k} {C : Cut α β}
  {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {f : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ (Dual ℂ D.h)}
  {K : ABPTV.CompactRealization A} [MeasurableSpace K.K] [BorelSpace K.K]
  {μ τ : CompactType A} {J : Ray → HC.{0} ρ.pair}
  {S : Ray → Representations.{0} P.pairCoordinates}
  (F : PlaneFamily C x h j P K.complexPoints S (fun u ↦ ABPTV.inCoordinates ρ (J u)) μ τ)
  {Y : HC.{0} ρ.pair} (hY : J origin = Y)

namespace PlaneFamily
include F hY in
theorem whole_series {e : Basis (Fin n ⊕ Fin k) ℂ (Dual ℂ D.h)}
    (h23 : ABPTV.Theorem23Statement P)
    (π : TailProjection e f LinearMap.id C.size (SectionFive.zeroLength_le β))
    (hb : C.initial f = spinRows e α β) (hτ : D.IsHighestWeight τ (C.raised f j)) :
    PlaneSeries e Y μ h23 C x h j := by
  subst Y
  refine .whole F (LinearEquiv.refl ℂ _) (Representations.intertwines_id _) ?_
  have he := π.plane_shift (C := C) j
  rw [LinearMap.comp_id,hb] at he
  exact (sub_left_inj.mp he : C.raised f j = _) ▸ hτ

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P₀ : CartanPair A₀ g₀} [ρ₀ : P₀.pairCoordinates.Presentation]
  {D₀ : CompactWeightData P₀} {X : HC.{0} ρ₀.pair}
  {e : Basis (Fin n ⊕ Fin k) ℂ (Dual ℂ D₀.h)} {δ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀} {p : D₀.h →ₗ[ℂ] D.h}

include F hY in
theorem retained_series
    (π : TailProjection e f p C.size (SectionFive.zeroLength_le β))
    (hμ : D.IsHighestWeight μ (C.initial f)) (hτ : D.IsHighestWeight τ (C.raised f j))
    (hr : P.AdjointDefinedOverReal)
    (L : CoveredFactor D₀ X δ (spinRows e α β) h23 D p (C.initial f)
      (P.pairCoordinatesConjugation hr) (ABPTV.inCoordinates ρ Y)) :
    PlaneSeries e X δ h23 C x h j := by
  subst Y
  exact .proper F π hμ hτ L

#print axioms whole_series
#print axioms retained_series
end PlaneFamily
end ClassicalFPP.SectionSeven
