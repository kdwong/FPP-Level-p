import ClassicalFPP.PairedRowReflections

/-! Vanishing of the nilradical half-sum in an orthogonal coordinate
on which the grading vanishes. The change of sign need not be a Weyl
group element. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix

variable {I V ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [Fintype ι] (E : Type*) (e : Basis I ℂ V)

theorem orthogonal_radical_coordinate_zero
    (r : ι → V) (hi : Function.Injective r)
    (hr : Set.range r = compactRowCoordinateRoots E e)
    (g : V →ₗ[ℂ] ℂ) (i : I) (hg : g (e i) = 0) :
    e.repr ((1 / 2 : ℂ) • ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < (g (r a)).re), r a) i = 0 := by
  let R := Module.preReflection (e i) (2 • e.coord i)
  have hn : (2 • e.coord i) (e i) = 2 := by simp [Basis.coord_apply, Finsupp.single_apply]
  have hR : Function.Involutive R := Module.involutive_preReflection hn
  have hpres : Set.MapsTo R (Set.range r) (Set.range r) := by
    rw [hr]
    exact complex_coordinate_short_reflection_preserves E e i
  have hgrade (v : V) : g (R v) = g v := by
    simp [R,Module.preReflection_apply,hg]
  have hcoord (v : V) : e.repr (R v) i = -e.repr v i := by
    simp [R,Module.preReflection_apply,Basis.coord_apply,Finsupp.single_apply,two_smul]
    <;> ring
  let S := (Finset.univ.filter (fun a ↦ 0 < (g (r a)).re)).image r
  have hS (v : V) (hv : v ∈ S) : R v ∈ S := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb⟩ := hpres (Set.mem_range_self a)
    refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hb⟩
    rw [hb,hgrade]
    exact (Finset.mem_filter.mp ha).2
  have hz : (∑ v ∈ S, e.repr v i) = 0 := by
    apply CharZero.neg_eq_self_iff.mp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun v _ ↦ R v) hS
      (fun _ _ _ _ he ↦ hR.injective he) (fun v hv ↦ ⟨R v,hS v hv,hR v⟩)
      (fun v _ ↦ (hcoord v).symm)
  have he := Finset.sum_image (s := Finset.univ.filter (fun a ↦ 0 < (g (r a)).re))
    (f := fun v ↦ e.repr v i) hi.injOn
  rw [map_smul,Finsupp.smul_apply,map_sum,Finsupp.finsetSum_apply,← he,hz,smul_zero]

end ClassicalFPP.SectionSix
