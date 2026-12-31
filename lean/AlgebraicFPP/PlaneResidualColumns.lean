import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenFrobenius

/-! Frobenius evaluation in the presence of a residual coefficient of
arbitrary dimension. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


variable {K H : Type} [Group K] [Group H] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {F : Type} [AddCommGroup F] [Module ℂ F] {α : Representation ℂ K F}
    {r : K} (R : Reflection χ r)


open LinearMap
variable {ι : Type}

theorem finite_columns (b : Basis ι ℂ W) (v : V ⊗[ℂ] W) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → ∑ k ∈ t, (tensorComponent (b.coord k) v) ⊗ₜ[ℂ] b k = v := by
  obtain ⟨q,hq⟩ := TensorProduct.eq_repr_basis_right b v
  change (∑ k ∈ q.support, q k ⊗ₜ[ℂ] b k) = v at hq
  have e (t : Finset ι) (h : q.support ⊆ t) : (∑ k ∈ t, q k ⊗ₜ[ℂ] b k) = v := by
    rw [← hq]
    exact (Finset.sum_subset h (by
      intro a _ ha
      rw [Finsupp.notMem_support_iff.mp ha,TensorProduct.zero_tmul])).symm
  refine ⟨q.support,fun t ht ↦ ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun k hk ↦ ?_) (e t ht)
  rw [← e t ht,map_sum]
  simp only [tensorComponent_tmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp [hk]

theorem finite_maps (b : Basis ι ℂ W) [FiniteDimensional ℂ F] (f : F →ₗ[ℂ] V ⊗[ℂ] W) :
    ∃ s : Finset ι, ∀ v, (∑ k ∈ s, (tensorComponent (b.coord k) (f v)) ⊗ₜ[ℂ] b k) = f v := by
  let a := Module.finBasis ℂ F
  choose t ht using fun j ↦ finite_columns b (f (a j))
  let s := Finset.univ.biUnion t
  let A : F →ₗ[ℂ] V ⊗[ℂ] W := ∑ k ∈ s,
    (TensorProduct.mk ℂ V W).flip (b k) ∘ₗ (tensorComponent (b.coord k) ∘ₗ f)
  have ev (v : F) : A v = ∑ k ∈ s, (tensorComponent (b.coord k) (f v)) ⊗ₜ[ℂ] b k := by
    unfold A
    rw [LinearMap.sum_apply]
    rfl
  have hA : A = f := by
    apply a.ext
    intro j
    rw [ev]
    exact ht j s (Finset.subset_biUnion_of_mem t (Finset.mem_univ j))
  exact ⟨s,fun v ↦ (ev v).symm.trans (LinearMap.congr_fun hA v)⟩

theorem tensor_separates (e : Y →ₗ[ℂ] V)
    (hd : ∀ y, (∀ h, ψ h = 1 → e (σ h y) = 0) → y = 0) (v : Y ⊗[ℂ] W)
    (hv : ∀ h, ψ h = 1 → e.rTensor W ((σ h).rTensor W v) = 0) : v = 0 := by
  let b := Module.Free.chooseBasis ℂ W
  obtain ⟨s,hs⟩ := finite_columns b v
  rw [← hs s (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hd (tensorComponent (b.coord k) v) ?_,TensorProduct.zero_tmul]
  intro h hh
  have he := congrArg (tensorComponent (b.coord k) (M := V)) (hv h hh)
  simpa only [LinearMap.rTensor, tensorComponent_map,comp_id,map_zero] using he

#print axioms finite_maps
#print axioms tensor_separates
end ClassicalFPP.SectionSeven.ParityTensor
