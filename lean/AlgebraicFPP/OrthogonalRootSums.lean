import AlgebraicFPP.AngularRootEnumeration

/-! Sums of the positive roots in the orthogonal compact Cartan,
including the terminal coordinate of type D. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionNine.PairedSums
variable {V : Type*} [AddCommGroup V] {n : ℕ}
  (x : Fin n → V) (F : Fin n → V →+ ℂ)
  (hx : ∀ i j, F i (x j) = if i = j then 1 else 0)

def longRoots : Finset V := (below n).image (minus x) ∪ (below n).image (plus x)

theorem below_subset : below n ⊆ onOrBelow n := by
  simp only [below,onOrBelow,subset_iff,mem_filter,mem_univ,true_and]
  exact fun _ h ↦ h.le

include hx

theorem sum_longRoots :
    (∑ v ∈ longRoots x, v) = triangle x + triangle x - ((∑ i, x i) + ∑ i, x i) := by
  have hsplit : onOrBelow n = below n ∪ (univ : Finset (Fin n)).diag := by
    ext p
    simp [below,onOrBelow,le_iff_lt_or_eq]
  have hdis : Disjoint (below n) (univ : Finset (Fin n)).diag := by
    rw [disjoint_left]
    exact fun p hp h ↦ ((mem_filter.mp hp).2).ne (mem_diag.mp h).2
  have hsub : (below n).image (plus x) ⊆ (onOrBelow n).image (plus x) :=
    image_mono (plus x) below_subset
  have hi : Set.InjOn (plus x) (below n) :=
    (plus_injective x F hx).mono (fun _ hp ↦ below_subset hp)
  have he := sum_pair_roots x F hx
  rw [sum_union (disjoint_images x F hx),sum_image (plus_injective x F hx),
    hsplit,sum_union hdis,sum_diag] at he
  unfold longRoots
  rw [sum_union ((disjoint_images x F hx).mono_right hsub),sum_image hi,eq_sub_iff_add_eq]
  simpa only [plus,sum_add_distrib,add_assoc] using he

theorem single_injective : Function.Injective x := by
  intro i j he
  by_contra h
  have hh := congrArg (F i) he
  rw [hx,hx,if_pos rfl,if_neg h] at hh
  exact one_ne_zero hh

theorem disjoint_single : Disjoint (longRoots x) (univ.image x) := by
  let s : V →+ ℂ := ∑ i, F i
  have he (j) : s (x j) = 1 := by simp [s,hx]
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv'
  rcases mem_union.mp hv with h|h
  · obtain ⟨p,_,hp⟩ := mem_image.mp h
    have hc := congrArg s hp
    simp [minus,he] at hc
  · obtain ⟨p,_,hp⟩ := mem_image.mp h
    have hc := congrArg s hp
    norm_num [plus,he] at hc

theorem sum_BD (odd : Bool) :
    (∑ v ∈ longRoots x ∪ (if odd then univ.image x else ∅), v) =
      triangle x + triangle x - ((∑ i, x i) + ∑ i, x i) + odd.toNat • ∑ i, x i := by
  cases odd
  · simp [sum_longRoots x F hx]
  · simp only [if_true,sum_union (disjoint_single x F hx),sum_longRoots x F hx,
      sum_image (single_injective x F hx).injOn,Bool.toNat_true,one_smul]

end ClassicalFPP.SectionNine.PairedSums
