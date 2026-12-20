import ClassicalFPP.SectionFourOriginalGradedCompact

/-! Positive root subalgebras under actual Cartan-compatible inclusions. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem positive_eigenvalue_re
    {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    {x : V} (hx : x ≠ 0) {z : ℂ} (he : x ∈ A.eigenspace z)
    (hp : x ∈ ⨆ w : ℂ, ⨆ (_ : 0 < w.re), A.eigenspace w) : 0 < z.re := by
  by_contra hz
  have hd := A.eigenspaces_iSupIndep.disjoint_biSup
    (x := z) (y := {w : ℂ | 0 < w.re}) hz
  exact hx (Submodule.disjoint_def.mp hd x he hp)

variable {n r : ℕ}
local notation "G" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "h" => originalNativeFullCartan n
local notation "k" => originalNativeFullCartan r

/-- A genuine Cartan-compatible inclusion identifies positive root
subalgebras when the two positive elements give the same signs on the
actual roots of the smaller algebra. -/
theorem originalPositiveCartanMap_mem_iff
    (u : Fin r → ℝ) (v : Fin n → ℝ)
    (f : L →ₗ⁅ℂ⁆ G) (hf : Function.Injective f)
    (i : k →ₗ⁅ℂ⁆ h) (p : h →ₗ⁅ℂ⁆ k)
    (hi : ∀ T : k, f T.val = (i T).val)
    (ha : ∀ (T : h) (x : L), ⁅T.val, f x⁆ = f ⁅(p T).val, x⁆)
    (hs : ∀ α : (k).root,
      0 < (α.1 (originalNativeFullCartanParameter r u)).re ↔
        0 < (α.1 (p (originalNativeFullCartanParameter n v))).re)
    (x : L) :
    f x ∈ originalGradedRadical n v ↔ x ∈ originalGradedRadical r u := by
  let U : LieSubmodule ℂ (h) G :=
    ⨆ χ : Module.Dual ℂ (h), ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter n v)).re),
      rootSpace (h) (χ : h → ℂ)
  let S : LieSubmodule ℂ (k) L :=
    { toSubmodule := U.toSubmodule.comap f.toLinearMap
      lie_mem := by
        intro T y hy
        change f ⁅T.val, y⁆ ∈ U
        rw [f.map_lie, hi T]
        exact U.lie_mem hy }
  have hroot {χ : Weight ℂ (k) L} {y : L} (hy : y ≠ 0)
      (hyr : y ∈ rootSpace (k) χ) (hyp : f y ∈ U) :
      0 < (χ (p (originalNativeFullCartanParameter n v))).re := by
    apply positive_eigenvalue_re (originalCompactGradingAction n v)
      (fun he ↦ hy (hf (he.trans (map_zero f).symm)))
    · apply Module.End.mem_eigenspace_iff.mpr
      change ⁅(originalNativeFullCartanParameter n v).val, f y⁆ = _
      have he := IsKilling.lie_eq_smul_of_mem_rootSpace hyr (p (originalNativeFullCartanParameter n v))
      change ⁅(p (originalNativeFullCartanParameter n v)).val, y⁆ =
        χ (p (originalNativeFullCartanParameter n v)) • y at he
      rw [ha, he, map_smul]
    · change f y ∈ (originalGradedRadical n v).toSubmodule at hyp
      rw [originalGradedRadical_eq_gradingPart] at hyp
      exact hyp
  constructor
  · intro hx
    have hle : S.toSubmodule ≤ (originalGradedRadical r u).toSubmodule := by
      rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := S)),
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ y hy ↦ ?_
      by_cases hy0 : y = 0
      · rw [hy0]; exact Submodule.zero_mem _
      have hp := hroot hy0 hy.2 hy.1
      have hn : χ.IsNonZero := by
        intro hz
        have he := congrFun hz (p (originalNativeFullCartanParameter n v))
        rw [he] at hp
        simpa only [Pi.zero_apply, Complex.zero_re, lt_self_iff_false] using hp
      let α : (k).root := ⟨χ, by simpa [LieSubalgebra.root] using hn⟩
      exact LieSubmodule.mem_iSup_of_mem χ.toLinear
        (LieSubmodule.mem_iSup_of_mem ((hs α).mpr hp) hy.2)
    exact hle (show x ∈ S from hx)
  · intro hx
    change x ∈ ⨆ χ : Module.Dual ℂ (k),
      ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter r u)).re), rootSpace (k) (χ : k → ℂ) at hx
    change f x ∈ (originalGradedRadical n v).toSubmodule
    rw [originalGradedRadical_eq_gradingPart]
    induction hx using LieSubmodule.iSup_induction' with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | mem χ y hy =>
      by_cases hp : 0 < (χ (originalNativeFullCartanParameter r u)).re
      · have hyr : y ∈ rootSpace (k) (χ : k → ℂ) := by simpa only [iSup_pos hp] using hy
        by_cases hy0 : y = 0
        · rw [hy0, map_zero]; exact Submodule.zero_mem _
        have hne : rootSpace (k) (χ : k → ℂ) ≠ ⊥ := fun he ↦
          hy0 ((LieSubmodule.mem_bot _).mp (he ▸ hyr))
        let w : Weight ℂ (k) L := ⟨χ, hne⟩
        have hn : w.IsNonZero := by
          intro hz
          have he := congrFun hz (originalNativeFullCartanParameter r u)
          change χ (originalNativeFullCartanParameter r u) = 0 at he
          rw [he] at hp
          simpa only [Pi.zero_apply, Complex.zero_re, lt_self_iff_false] using hp
        let α : (k).root := ⟨w, by simpa [LieSubalgebra.root] using hn⟩
        refine Submodule.mem_iSup_of_mem (χ (p (originalNativeFullCartanParameter n v)))
          (Submodule.mem_iSup_of_mem ((hs α).mp hp) ?_)
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅(originalNativeFullCartanParameter n v).val, f y⁆ = _
        have he := IsKilling.lie_eq_smul_of_mem_rootSpace hyr (p (originalNativeFullCartanParameter n v))
        change ⁅(p (originalNativeFullCartanParameter n v)).val, y⁆ =
          χ (p (originalNativeFullCartanParameter n v)) • y at he
        rw [ha, he, map_smul]
      · have hy0 : y = 0 := (LieSubmodule.mem_bot _).mp (by simpa only [iSup_neg hp] using hy)
        rw [hy0, map_zero]; exact Submodule.zero_mem _

end ClassicalFPP.SectionFour
