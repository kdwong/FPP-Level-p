import ClassicalFPP.SectionFourCentralOrdinaryCompactSplitFixed
import ClassicalFPP.SectionFourCentralOrdinarySplitProjection
import ClassicalFPP.SectionFourCentralOrdinaryPairAdjoint
import ClassicalFPP.RationalKillingFixed
import ClassicalFPP.RationalOrthogonalProjection

/-! Rational invariance of the Killing-orthogonal split projection. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "P" => centralOriginalOrdinaryAmbientPair s hs

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The Killing form identifies the split Cartan with a subspace of its
linear dual. -/
private def centralSplitKillingMap : (G).splitSpace →ₗ[ℂ]
    Module.Dual ℂ (G).splitSpace where
  toFun Z := {
    toFun := fun Y ↦ killingForm ℂ g ((G).splitInclusion Z) ((G).splitInclusion Y)
    map_add' Y W := by
      change killingForm ℂ g ((G).splitInclusion Z)
        ((G).splitInclusion (Y + W)) = _
      simp only [map_add]
    map_smul' t Y := by
      change killingForm ℂ g ((G).splitInclusion Z)
        ((G).splitInclusion (t • Y)) = _
      simp only [map_smul, RingHom.id_apply] }
  map_add' Z W := by
    ext Y
    change killingForm ℂ g ((G).splitInclusion (Z + W))
      ((G).splitInclusion Y) = _
    simp only [map_add, LinearMap.add_apply]
    rfl
  map_smul' t Z := by
    ext Y
    change killingForm ℂ g ((G).splitInclusion (t • Z))
      ((G).splitInclusion Y) = _
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
    rfl

/-- The Killing form is nondegenerate on the actual split Cartan. -/
private theorem centralSplitKillingMap_injective :
    Function.Injective (centralSplitKillingMap s hs hpos μ hμ hlen hform) := by
  intro Z W hZW
  let T : (G).splitSpace := Z - W
  have hzero (Y : (G).splitSpace) :
      killingForm ℂ g ((G).splitInclusion T) ((G).splitInclusion Y) = 0 := by
    have h := LinearMap.congr_fun hZW Y
    change killingForm ℂ g ((G).splitInclusion Z) ((G).splitInclusion Y) =
      killingForm ℂ g ((G).splitInclusion W) ((G).splitInclusion Y) at h
    change killingForm ℂ g ((G).splitInclusion (Z - W)) ((G).splitInclusion Y) = 0
    simpa only [map_sub, LinearMap.sub_apply, sub_eq_zero] using h
  have hp := centralOriginalSplitProjection_eq_zero_of_killing
    s hs hpos μ hμ hlen hform ((G).splitInclusion T) hzero
  have ht : centralOriginalSplitProjection s hs hpos μ hμ hlen hform
      ((G).splitInclusion T) = T := by
    apply Subtype.ext
    change (centralOriginalSplitProjection s hs hpos μ hμ hlen hform T.val.val).val = T.val
    rw [centralOriginalSplitProjection_cartan]
    change ((G).splitPart T.val).val = T.val
    exact congrArg Subtype.val ((G).splitPart_id T)
  have hT : T = 0 := ht.symm.trans hp
  exact sub_eq_zero.mp hT

/-- The actual Killing-orthogonal split projection is fixed by the full
rational compact stabilizer. -/
theorem centralOriginalSplitProjection_adjoint_invariant (X : g) :
    (centralOriginalSplitProjection s hs hpos μ hμ hlen hform).rTensor B
        ((P).adjoint.coact X) =
      centralOriginalSplitProjection s hs hpos μ hμ hlen hform X ⊗ₜ[ℂ]
        (1 : B) := by
  let K := centralSplitKillingMap s hs hpos μ hμ hlen hform
  let f : (G).splitSpace → (g →ₗ[ℂ] ℂ) :=
    fun Y ↦ (killingForm ℂ g).flip ((G).splitInclusion Y)
  apply ClassicalFPP.projection_rational_of_invariant_pairings
    (π := centralOriginalSplitProjection s hs hpos μ hμ hlen hform)
    (K := K) (c := (P).adjoint.coact) (f := f)
    (centralSplitKillingMap_injective s hs hpos μ hμ hlen hform)
  · intro Y
    apply LinearMap.ext
    intro Z
    change killingForm ℂ g
      ((G).splitInclusion
        (centralOriginalSplitProjection s hs hpos μ hμ hlen hform Z))
      ((G).splitInclusion Y) = killingForm ℂ g Z ((G).splitInclusion Y)
    exact (centralOriginalSplitProjection_orthogonal
      s hs hpos μ hμ hlen hform Z Y).symm
  · intro Y Z
    exact RationalComodule.killingForm_fixed_rational
      (P).adjoint (centralOriginalOrdinaryAmbient_preservesBracket s hs)
      ((G).splitInclusion Y)
      (centralOriginalOrdinaryAdjoint_fixes_splitSpace
        s hs hpos μ hμ hlen hform Y) Z

end ClassicalFPP.SectionFour
