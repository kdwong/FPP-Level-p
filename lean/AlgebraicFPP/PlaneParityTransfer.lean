import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityMatrix

/-! Transfer of subspaces between two tensor products with the same
residual factor. This will be used before and after grouping all
positive exponents of equal value. -/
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

/-- Simultaneous realization of the two signs in the first space. -/
def BothSigns (s : End ℂ V) := ∃ (v : V) (f : Dual ℂ V), f v = 1 ∧ f (s v) = 0

/-- Transfer by all linear maps respecting the orientation. -/
def transfer (s : End ℂ V) (t : End ℂ Y)
    (S : Submodule ℂ (Y ⊗[ℂ] W)) : Submodule ℂ (V ⊗[ℂ] W) where
  carrier := {z | ∀ a : V →ₗ[ℂ] Y, Preserves s t a → a.rTensor W z ∈ S}
  add_mem' hx hy a ha := by rw [map_add]; exact S.add_mem (hx a ha) (hy a ha)
  zero_mem' a _ := by rw [map_zero]; exact S.zero_mem
  smul_mem' k _ hx a ha := by rw [map_smul]; exact S.smul_mem k (hx a ha)

theorem mem_transfer {S : Submodule ℂ (Y ⊗[ℂ] W)} {z : V ⊗[ℂ] W} :
    z ∈ transfer s t S ↔ ∀ a : V →ₗ[ℂ] Y, Preserves s t a → a.rTensor W z ∈ S := Iff.rfl

theorem transfer_mono {S S' : Submodule ℂ (Y ⊗[ℂ] W)} (h : S ≤ S') :
    transfer s t S ≤ transfer s t S' :=
  fun _ hz a ha ↦ h (hz a ha)

private theorem finite_coordinates {ι : Type} (e : Basis ι ℂ V) (z : V ⊗[ℂ] W) :
    ∃ S : Finset ι, ∀ T : Finset ι, S ⊆ T →
      (∑ i ∈ T, ((e.coord i).smulRight (e i)).rTensor W z) = z := by
  obtain ⟨q,hq⟩ := TensorProduct.eq_repr_basis_left e z
  refine ⟨q.support,fun T hT ↦ ?_⟩
  rw [← hq]
  change (∑ i ∈ T, ((e.coord i).smulRight (e i)).rTensor W
    (∑ j ∈ q.support, e j ⊗ₜ[ℂ] q j)) = ∑ j ∈ q.support, e j ⊗ₜ[ℂ] q j
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_eq_single_of_mem j (hT hj)]
  · simp
  intro i _ hij
  simp [hij]

/-- Transfer in the two directions returns a subspace of the original
space. No irreducibility is used. -/
theorem transfer_back_le (hs : s * s = 1) (ht : t * t = 1) (h : BothSigns t)
    (S : Submodule ℂ (V ⊗[ℂ] W)) : transfer s t (transfer t s S) ≤ S := by
  obtain ⟨y,g,hg,hg'⟩ := h
  intro z hz
  let e := Module.Free.chooseBasis ℂ V
  obtain ⟨A,hA⟩ := finite_coordinates e z
  obtain ⟨B,hB⟩ := finite_coordinates e (s.rTensor W z)
  let u := fun i ↦ (e.coord i).smulRight (e i)
  have hi (i) : (u i).rTensor W z + s.rTensor W ((u i).rTensor W (s.rTensor W z)) ∈ S := by
    have hh := hz _ (preserves_symmetrize s t hs ht (e.coord i) y) _
      (preserves_symmetrize t s ht hs g (e i))
    rw [← LinearMap.rTensor_comp_apply, rank_one s t ht y g hg hg', LinearMap.rTensor_add,
        LinearMap.add_apply, LinearMap.rTensor_comp, LinearMap.rTensor_comp,
        LinearMap.comp_apply, LinearMap.comp_apply] at hh
    exact hh
  have he : s.rTensor W (s.rTensor W z) = z := by
    rw [← LinearMap.rTensor_comp_apply, show s.comp s = LinearMap.id from hs]
    simp
  have hm := S.sum_mem (t := A ∪ B) (fun i _ ↦ hi i)
  rw [Finset.sum_add_distrib,← map_sum] at hm
  change (∑ i ∈ A ∪ B, ((e.coord i).smulRight (e i)).rTensor W z) +
      s.rTensor W (∑ i ∈ A ∪ B, ((e.coord i).smulRight (e i)).rTensor W (s.rTensor W z)) ∈ S at hm
  rw [hA _ Finset.subset_union_left,hB _ Finset.subset_union_right,he,← two_smul ℂ] at hm
  exact (S.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hm

theorem le_transfer_back (t : End ℂ Y) {S : Submodule ℂ (V ⊗[ℂ] W)}
    (h : ∀ f : End ℂ V, Preserves s s f → ∀ z ∈ S, f.rTensor W z ∈ S) :
    S ≤ transfer s t (transfer t s S) := by
  intro z hz a ha b hb
  rw [← LinearMap.rTensor_comp_apply]
  exact h _ (fun x ↦ (hb (a x)).trans (congrArg b (ha x))) z hz

#print axioms transfer_back_le
end ClassicalFPP.SectionSeven.ParityTensor
