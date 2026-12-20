import ClassicalFPP.RootSpaceTransportComplex
import ClassicalFPP.RootGradedLeviDecomposition

/-! Transport of real-graded root sums under complex Lie equivalences. -/

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieRing M] [LieAlgebra ℂ M]

theorem gradedRootSum_map_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (H : a) (p : ℝ → Prop) :
    (⨆ χ : Module.Dual ℂ a,
      ⨆ (_ : p (χ H).re), (rootSpace a (χ : a → ℂ)).toSubmodule).map
        e.toLinearEquiv.toLinearMap =
      ⨆ ψ : Module.Dual ℂ b,
        ⨆ (_ : p (ψ ((e.ofSubalgebras a b hmap) H)).re),
          (rootSpace b (ψ : b → ℂ)).toSubmodule := by
  let f := e.ofSubalgebras a b hmap
  simp only [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    let ψ : Module.Dual ℂ b := χ.comp f.symm.toLinearMap
    have heq : (fun X : a ↦ ψ (f X)) = (χ : a → ℂ) := by
      funext X
      exact congrArg χ (f.symm_apply_apply X)
    have hspace : (rootSpace a (χ : a → ℂ)).toSubmodule.map
        e.toLinearEquiv.toLinearMap = (rootSpace b (ψ : b → ℂ)).toSubmodule := by
      rw [← heq]
      exact rootSpace_map_of_complex_lieEquiv e a b hmap ψ
    rw [hspace]
    have hψ : p (ψ (f H)).re := by simpa [ψ] using hχ
    exact le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl)
  · refine iSup_le fun ψ ↦ iSup_le fun hψ ↦ ?_
    let χ : Module.Dual ℂ a := ψ.comp f.toLinearMap
    have hspace : (rootSpace a (χ : a → ℂ)).toSubmodule.map
        e.toLinearEquiv.toLinearMap = (rootSpace b (ψ : b → ℂ)).toSubmodule := by
      exact rootSpace_map_of_complex_lieEquiv e a b hmap ψ
    rw [← hspace]
    have hχ : p (χ H).re := hψ
    exact le_iSup_of_le χ (le_iSup_of_le hχ le_rfl)

theorem nonnegativeRootSubalgebra_map_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (H : a) :
    (nonnegativeRootSubalgebra a H).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (nonnegativeRootSubalgebra b ((e.ofSubalgebras a b hmap) H)).toSubmodule := by
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact gradedRootSum_map_of_complex_lieEquiv e a b hmap H (fun r ↦ 0 ≤ r)

theorem nonnegativeRootSubalgebra_comap_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (H : a) :
    nonnegativeRootSubalgebra a H =
      (nonnegativeRootSubalgebra b ((e.ofSubalgebras a b hmap) H)).comap e.toLieHom := by
  have hm := nonnegativeRootSubalgebra_map_of_complex_lieEquiv e a b hmap H
  ext X
  constructor
  · intro hX
    have hEX : e X ∈ (nonnegativeRootSubalgebra a H).toSubmodule.map
        e.toLinearEquiv.toLinearMap := ⟨X, hX, rfl⟩
    rwa [hm] at hEX
  · intro hEX
    have hmapX : e X ∈ (nonnegativeRootSubalgebra a H).toSubmodule.map
        e.toLinearEquiv.toLinearMap := by rwa [hm]
    obtain ⟨Y, hY, hYX⟩ := hmapX
    exact (e.injective hYX) ▸ hY

theorem positiveRootSubalgebra_comap_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (H : a) :
    positiveRootSubalgebra a H =
      (positiveRootSubalgebra b ((e.ofSubalgebras a b hmap) H)).comap e.toLieHom := by
  have hm : (positiveRootSubalgebra a H).toSubmodule.map
      e.toLinearEquiv.toLinearMap =
      (positiveRootSubalgebra b ((e.ofSubalgebras a b hmap) H)).toSubmodule := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    exact gradedRootSum_map_of_complex_lieEquiv e a b hmap H (fun r ↦ 0 < r)
  ext X
  constructor
  · intro hX
    have hEX : e X ∈ (positiveRootSubalgebra a H).toSubmodule.map
        e.toLinearEquiv.toLinearMap := ⟨X, hX, rfl⟩
    rwa [hm] at hEX
  · intro hEX
    have hmapX : e X ∈ (positiveRootSubalgebra a H).toSubmodule.map
        e.toLinearEquiv.toLinearMap := by rwa [hm]
    obtain ⟨Y, hY, hYX⟩ := hmapX
    exact (e.injective hYX) ▸ hY

theorem zeroRealRootSubalgebra_map_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (H : a) :
    (zeroRealRootSubalgebra a H).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (zeroRealRootSubalgebra b ((e.ofSubalgebras a b hmap) H)).toSubmodule := by
  simp only [zeroRealRootSubalgebra_toSubmodule]
  exact gradedRootSum_map_of_complex_lieEquiv e a b hmap H (fun r ↦ r = 0)

theorem zeroRealRootSubalgebra_comap_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (H : a) :
    zeroRealRootSubalgebra a H =
      (zeroRealRootSubalgebra b ((e.ofSubalgebras a b hmap) H)).comap e.toLieHom := by
  have hm := zeroRealRootSubalgebra_map_of_complex_lieEquiv e a b hmap H
  ext X
  constructor
  · intro hX
    have hEX : e X ∈ (zeroRealRootSubalgebra a H).toSubmodule.map
        e.toLinearEquiv.toLinearMap := ⟨X, hX, rfl⟩
    rwa [hm] at hEX
  · intro hEX
    have hmapX : e X ∈ (zeroRealRootSubalgebra a H).toSubmodule.map
        e.toLinearEquiv.toLinearMap := by rwa [hm]
    obtain ⟨Y, hY, hYX⟩ := hmapX
    exact (e.injective hYX) ▸ hY

end ClassicalFPP
