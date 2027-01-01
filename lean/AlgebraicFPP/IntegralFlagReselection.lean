import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPositions

/-! A second regular element defining the same positive compact roots
preserves highest weights, costs and the positions of the occurring types. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSix
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g}

structure Reselection (D : CompactWeightData P) where
  t : D.h
  reg : ∀ χ : D.h.root, (χ.val t).re ≠ 0
  same : ∀ χ : D.h.root, 0 < (χ.val D.positiveElement).re ↔ 0 < (χ.val t).re

namespace Reselection
variable {D : CompactWeightData P} (R : Reselection D)

def data : CompactWeightData P := {D with positiveElement := R.t, regular := R.reg}

theorem algebra :
    positiveRootSubalgebra D.h D.positiveElement = positiveRootSubalgebra D.h R.t := by
  apply LieSubalgebra.toSubmodule_injective
  have inc (U V : D.h) (hs : ∀ α : D.h.root, 0 < (α.1 U).re → 0 < (α.1 V).re) :
      (positiveRootSubalgebra D.h U).toSubmodule ≤
      (positiveRootSubalgebra D.h V).toSubmodule := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hspace : rootSpace D.h (χ : D.h → ℂ) = ⊥
    · simp [hspace]
    have hχ0 : χ ≠ 0 := by
      intro he
      simp [he] at hχ
    let w : Weight ℂ D.h P.k := ⟨χ, hspace⟩
    have hw : w.IsNonZero := fun he ↦ hχ0 (DFunLike.coe_injective he)
    let α : D.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    have hα : 0 < (α.1 V).re := hs α hχ
    exact le_iSup_of_le χ (le_iSup_of_le hα le_rfl)
  exact le_antisymm (inc _ _ fun α ↦ (R.same α).mp) (inc _ _ fun α ↦ (R.same α).mpr)

theorem highest (μ : CompactType A) (η : Dual ℂ D.h) :
    D.IsHighestWeight μ η ↔ R.data.IsHighestWeight μ η := by
  unfold CompactWeightData.IsHighestWeight
  rw [R.algebra]
  rfl

theorem rho : D.rho = R.data.rho := by
  have he : (fun χ : D.h.root ↦ 0 < (χ.val D.positiveElement).re) =
      (fun χ : D.h.root ↦ 0 < (χ.val R.t).re) := by
    funext χ
    exact propext (R.same χ)
  unfold CompactWeightData.rho
  simp only [he]
  rfl

theorem cost (η : Dual ℂ D.h) : D.cost η = R.data.cost η := by
  unfold CompactWeightData.cost
  rw [R.rho]
  rfl

theorem lowest {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A V) (μ : CompactType A) :
    D.IsLowest c μ ↔ R.data.IsLowest c μ := by
  unfold CompactWeightData.IsLowest
  simp only [R.highest,R.cost]
  rfl

#print axioms lowest
end Reselection
end ClassicalFPP.SectionSix
namespace ClassicalFPP.SectionSix



variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {η : Dual ℂ D.h} {h23 : ABPTV.Theorem23Statement P}

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P' : CartanPair A g} [P'.pairCoordinates.Presentation] {D' : CompactWeightData P'}
  {r : D.h →ₗ[ℂ] D'.h} {η' : Dual ℂ D'.h} {hP : P'.AdjointDefinedOverReal}
  {J : Representations.{0} P'.pairCoordinates} {U : CompactType A}



theorem RetainedPositions.reselect (H : RetainedPositions D X μ η h23 D' r η' hP J)
    (S : Reselection D') :
    RetainedPositions D X μ η h23 S.data r η' hP J := by
  intro hl hw U hU pts sep
  obtain ⟨ho,h⟩ := H hl hw ((S.highest _ _).mpr hU) pts sep
  exact ⟨ho,fun τ ν ht ↦ h τ ν ((S.highest _ _).mpr ht)⟩

#print axioms RetainedPositions.reselect
end ClassicalFPP.SectionSix
