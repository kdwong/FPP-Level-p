import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSpaceTransport

/-! Transport of generalized root spaces under complex Lie equivalences. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace ClassicalFPP

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieRing M] [LieAlgebra ℂ M]

theorem lieEquiv_shiftedAdjoint_pow_complex (e : L ≃ₗ⁅ℂ⁆ M)
    (X Y : L) (c : ℂ) (k : ℕ) :
    e (((LieAlgebra.ad ℂ L X - c • (1 : Module.End ℂ L)) ^ k) Y) =
      ((LieAlgebra.ad ℂ M (e X) - c • (1 : Module.End ℂ M)) ^ k) (e Y) := by
  induction k with
  | zero => rfl
  | succ k hk =>
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, LieAlgebra.ad_apply,
      map_sub, e.map_lie, map_smul, hk]

theorem rootSpace_mem_iff_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (χ : b → ℂ) (Y : L) :
    Y ∈ rootSpace a (fun X ↦ χ ((e.ofSubalgebras a b hmap) X)) ↔
      e Y ∈ rootSpace b χ := by
  let f := e.ofSubalgebras a b hmap
  rw [mem_genWeightSpace, mem_genWeightSpace]
  constructor
  · intro h X
    obtain ⟨k, hk⟩ := h (f.symm X)
    change (((LieAlgebra.ad ℂ L ((f.symm X : a) : L) -
      χ (f (f.symm X)) • (1 : Module.End ℂ L)) ^ k) Y) = 0 at hk
    rw [f.apply_symm_apply] at hk
    refine ⟨k, ?_⟩
    change (((LieAlgebra.ad ℂ M (X : M) - χ X • (1 : Module.End ℂ M)) ^ k) (e Y)) = 0
    have he := lieEquiv_shiftedAdjoint_pow_complex e ((f.symm X : a) : L) Y (χ X) k
    have hfX : e (((f.symm X : a) : L)) = (X : M) :=
      congrArg Subtype.val (f.apply_symm_apply X)
    rw [hfX, hk, map_zero] at he
    exact he.symm
  · intro h X
    obtain ⟨k, hk⟩ := h (f X)
    change (((LieAlgebra.ad ℂ M (e (X : L)) -
      χ (f X) • (1 : Module.End ℂ M)) ^ k) (e Y)) = 0 at hk
    refine ⟨k, ?_⟩
    change (((LieAlgebra.ad ℂ L (X : L) - χ (f X) • (1 : Module.End ℂ L)) ^ k) Y) = 0
    apply e.injective
    have he := lieEquiv_shiftedAdjoint_pow_complex e (X : L) Y (χ (f X)) k
    exact he.trans (hk.trans e.map_zero.symm)

theorem rootSpace_map_of_complex_lieEquiv
    (e : L ≃ₗ⁅ℂ⁆ M) (a : LieSubalgebra ℂ L) (b : LieSubalgebra ℂ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (χ : b → ℂ) :
    ((rootSpace a (fun X ↦ χ ((e.ofSubalgebras a b hmap) X))).toSubmodule.map
        e.toLinearEquiv.toLinearMap) = (rootSpace b χ).toSubmodule := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (rootSpace_mem_iff_of_complex_lieEquiv e a b hmap χ X).mp hX
  · intro hY
    change Y ∈ rootSpace b χ at hY
    refine ⟨e.symm Y, ?_, e.apply_symm_apply Y⟩
    apply (rootSpace_mem_iff_of_complex_lieEquiv e a b hmap χ (e.symm Y)).mpr
    rw [e.apply_symm_apply]
    exact hY

end ClassicalFPP
