import SharedGK.Modules.Basic
import ClassicalFPP.HighestLineOfSimple
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.RationalCompactGKModule

/-! The highest eigenspace for a compact type, including a central torus. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

namespace BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
set_option maxHeartbeats 590000
theorem compact_highest_eigenline (δ : CompactType A₀) (μ : C.Weight)
    (v : Fin δ.dim → ℂ) (hv : v ≠ 0)
    (hvH : ∀ U : D.h, P.compactRationalAction δ.action (U : P.k) v = μ U • v)
    (hvN : ∀ U : positiveRootSubalgebra D.h D.positiveElement,
      P.compactRationalAction δ.action (U : P.k) v = 0) :
    (P.compactRationalAction δ.action D.positiveElement).eigenspace (μ D.positiveElement) =
      ℂ ∙ v := by
  let d := P.compactRationalAction δ.action
  let _ : LieRingModule P.k (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ d
  let _ : LieModule ℂ P.k (Fin δ.dim → ℂ) := LieModule.compLieHom _ d
  let _ : LieModule.IsIrreducible ℂ P.k (Fin δ.dim → ℂ) :=
    P.compactType_lieIrreducible_of_connected C.ambientPoints (P.compactTypeGKModule C.ambientPoints δ)
      C.ambientConnected (P.compactTypeGKModule_irreducible C.ambientPoints δ)
  let H := D.positiveElement
  let n := positiveRootSubalgebra D.h (-H)
  let b := nonnegativeRootSubalgebra D.h H
  let α : {a : ℂ // 0 < a.re} → ℂ := Subtype.val
  have hα (i : {a : ℂ // 0 < a.re}) : 0 < (α i).re := i.property
  have hn : n.toSubmodule ≤
      ⨆ i : {a : ℂ // 0 < a.re}, (LieModule.toEnd ℂ P.k P.k (H : P.k)).eigenspace (-α i) := by
    change (positiveRootSubalgebra D.h (-H)).toSubmodule ≤ _
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    let i : {a : ℂ // 0 < a.re} := ⟨-a H, by simpa only [map_neg] using ha⟩
    apply Submodule.mem_iSup_of_mem i
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : P.k), x⁆ = -(-a H) • x
    rw [neg_neg]
    exact C.compactRootSpace_lie_eq_smul a hx H
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hanz : aw.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩ he
  have hb {z : Fin δ.dim → ℂ} {η : C.Weight}
      (hz : ∀ U : D.h, d (U : P.k) z = η U • z)
      (hzN : ∀ U : positiveRootSubalgebra D.h H, d (U : P.k) z = 0)
      (Y : P.k) (hY : Y ∈ b) : ∃ c : ℂ, ⁅Y, z⁆ = c • z := by
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h H hreg
    have hY' : Y ∈ b.toSubmodule := hY
    obtain ⟨X, hX, Z, hZ, hXZ⟩ := Submodule.mem_sup.mp (hs ▸ hY')
    refine ⟨η ⟨X, hX⟩, ?_⟩
    change d Y z = _
    rw [← hXZ, map_add, LinearMap.add_apply, hzN ⟨Z, hZ⟩, add_zero]
    exact hz ⟨X, hX⟩
  have hspan := negative_sup_nonnegative_rootSubalgebra_eq_top D.h H
  have hve : ⁅(H : P.k), v⁆ = μ H • v := hvH H
  exact eigenspace_eq_span_of_simple n b hspan (H : P.k)
    α hα hn (μ H) v hv hve (hb hvH hvN)

#print axioms compact_highest_eigenline
end BottomLayerCartan
end ClassicalFPP
