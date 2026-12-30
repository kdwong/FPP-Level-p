import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Detection of a weight in an invariant subspace of a diagonalizable Lie action. -/

noncomputable section

open LieModule

set_option autoImplicit false

namespace ClassicalFPP

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing.IsNilpotent L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V]

private theorem genWeightSpace_le_iSup_integral {I : Type*} (ω : I → L → ℂ)
    (hω : (⨆ β, weightSpace V (ω β)) = ⊤) (χ : L → ℂ) :
    genWeightSpace V χ ≤ ⨆ β, ⨆ (_ : ω β = χ), weightSpace V (ω β) := by
  classical
  let S := ⨆ β, ⨆ (_ : ω β = χ), weightSpace V (ω β)
  let T := ⨆ β, ⨆ (_ : ω β ≠ χ), weightSpace V (ω β)
  have hS : S ≤ genWeightSpace V χ := by
    refine iSup_le fun β ↦ iSup_le fun hβ ↦ ?_
    rw [hβ]
    exact weightSpace_le_genWeightSpace V χ
  have htop : S ⊔ T = ⊤ := by
    apply top_unique
    rw [← hω]
    refine iSup_le fun β ↦ ?_
    by_cases hβ : ω β = χ
    · exact (le_iSup_of_le β (le_iSup (fun _ : ω β = χ ↦ weightSpace V (ω β)) hβ) : _ ≤ S).trans le_sup_left
    · exact (le_iSup_of_le β (le_iSup (fun _ : ω β ≠ χ ↦ weightSpace V (ω β)) hβ) : _ ≤ T).trans le_sup_right
  have hT : T ≤ ⨆ ψ ∈ {ψ : L → ℂ | ψ ≠ χ}, genWeightSpace V ψ := by
    exact iSup_le (fun β ↦ iSup_le (fun hβ ↦
      (weightSpace_le_genWeightSpace V (ω β)).trans
        (le_iSup_of_le (ω β) (le_iSup (fun _ : ω β ∈ {ψ : L → ℂ | ψ ≠ χ} ↦
          genWeightSpace V (ω β)) hβ))))
  have hd : Disjoint (genWeightSpace V χ) T :=
    ((iSupIndep_genWeightSpace ℂ L V).disjoint_biSup (by simp)).mono_right hT
  intro v hv
  have hmem : v ∈ S.toSubmodule ⊔ T.toSubmodule := by
    rw [← LieSubmodule.sup_toSubmodule, htop, LieSubmodule.top_toSubmodule]
    exact Submodule.mem_top
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hmem
  have ht' : t ∈ genWeightSpace V χ := by
    have h := (genWeightSpace V χ).sub_mem hv (hS hs)
    change s + t - s ∈ genWeightSpace V χ at h
    simpa only [add_sub_cancel_left] using h
  have h0 : t = 0 := by
    have h' : t ∈ (genWeightSpace V χ) ⊓ T := ⟨ht', ht⟩
    rw [hd.eq_bot] at h'
    exact h'
  change s ∈ S at hs
  change s + t ∈ S
  rwa [h0, add_zero]

/-- An invariant subspace is spanned by its intersections with the
specified weight spaces whenever those spaces span the ambient module. -/
theorem lieSubmodule_eq_iSup_inf_weightSpace {I : Type*} (ω : I → L → ℂ)
    (hω : (⨆ β, weightSpace V (ω β)) = ⊤) (W : LieSubmodule ℂ L V) :
    W = ⨆ β, W ⊓ weightSpace V (ω β) := by
  refine le_antisymm ?_ (iSup_le fun β ↦ inf_le_left)
  conv_lhs => rw [eq_iSup_inf_genWeightSpace (N := W)]
  apply iSup_le
  intro χ
  have h := genWeightSpace_le_iSup_integral ω hω (χ : L → ℂ)
  by_cases he : ∃ β, ω β = (χ : L → ℂ)
  · obtain ⟨β, hβ⟩ := he
    have he' : genWeightSpace V (χ : L → ℂ) ≤ weightSpace V (ω β) :=
      h.trans (iSup_le fun γ ↦ iSup_le fun hγ ↦ by rw [hβ, hγ])
    exact (inf_le_inf_left W he').trans (le_iSup (fun γ ↦ W ⊓ weightSpace V (ω γ)) β)
  · have hz : genWeightSpace V (χ : L → ℂ) ≤ ⊥ :=
      h.trans (iSup_le fun γ ↦ iSup_le fun hγ ↦ (he ⟨γ, hγ⟩).elim)
    exact (inf_le_right.trans hz).trans bot_le

/-- A nonzero linear map on a diagonal invariant subspace detects a
weight vector in that very subspace. -/
theorem lieSubmodule_map_detects_weight {I E : Type*} [AddCommGroup E] [Module ℂ E]
    (ω : I → L → ℂ) (hω : (⨆ β, weightSpace V (ω β)) = ⊤) (W : LieSubmodule ℂ L V)
    (f : W →ₗ[ℂ] E) (hf : f ≠ 0) :
    ∃ (β : I) (v : W), f v ≠ 0 ∧ (v : V) ∈ weightSpace V (ω β) := by
  by_contra! hn
  apply hf
  apply LinearMap.ker_eq_top.mp
  have hW : W.toSubmodule ≤ (LinearMap.ker f).map W.toSubmodule.subtype := by
    conv_lhs => rw [lieSubmodule_eq_iSup_inf_weightSpace ω hω W, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun β v hv ↦ ?_
    let u : W := ⟨v, hv.1⟩
    exact ⟨u, LinearMap.mem_ker.mpr (by_contra (fun h ↦ hn β u h hv.2)), rfl⟩
  apply top_unique
  intro v _
  obtain ⟨u, hu, he⟩ := hW v.property
  exact (Subtype.ext he : u = v) ▸ hu

/-- An eigenspace of an operator commuting with the Lie action contains a
weight vector in each invariant subspace on which the eigenvalue occurs,
provided the ambient module is spanned by its weights. -/
theorem lieSubmodule_exists_weight_in_eigenspace {I : Type*} (ω : I → L → ℂ)
    (hω : (⨆ β, weightSpace V (ω β)) = ⊤) (W : LieSubmodule ℂ L V)
    (D : Module.End ℂ V) (hD : ∀ (x : L) (v : V), D ⁅x, v⁆ = ⁅x, D v⁆)
    (s : ℂ) (v : V) (hvW : v ∈ W) (hv : v ≠ 0) (hvD : D v = s • v) :
    ∃ β w, w ∈ W ∧ w ≠ 0 ∧ w ∈ weightSpace V (ω β) ∧ D w = s • w := by
  let E : LieSubmodule ℂ L V :=
    { toSubmodule := W.toSubmodule ⊓ D.eigenspace s
      lie_mem := by
        intro x u hu
        refine ⟨W.lie_mem hu.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
        rw [hD, Module.End.mem_eigenspace_iff.mp hu.2, lie_smul] }
  have hE : (LinearMap.id : E →ₗ[ℂ] E) ≠ 0 := by
    intro h
    let v₀ : E := ⟨v, hvW, Module.End.mem_eigenspace_iff.mpr hvD⟩
    exact hv (congrArg Subtype.val (LinearMap.congr_fun h v₀))
  obtain ⟨β, w, hw, hwβ⟩ := lieSubmodule_map_detects_weight ω hω E LinearMap.id hE
  refine ⟨β, w.val, w.property.1, ?_, hwβ, Module.End.mem_eigenspace_iff.mp w.property.2⟩
  exact fun h ↦ hw (Subtype.ext h)

end ClassicalFPP
