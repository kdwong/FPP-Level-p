import ClassicalFPP.CompactLeviPositiveEigenspaces


noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "L" => Q.l.comap P.k.incl
local notation "N" => (positiveRootSubalgebra D.h D.positiveElement).comap (L).incl

/-- Among a finite family of compact-Cartan eigenvectors whose span is
Levi-stable, a nonzero vector of maximum real positive-element weight
is annihilated by the positive compact Levi algebra. -/
theorem exists_leviHighest_of_finite_stable_span {J : Type*} [Finite J]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : J → V) (a : J → C.Weight)
    (he : ∀ j H, d (C.compactCartanIntoLevi H) (v j) = a j H • v j)
    (hne : ∃ j, v j ≠ 0)
    (hstable : ∀ y : L, ∀ z ∈ Submodule.span ℂ (Set.range v),
      d y z ∈ Submodule.span ℂ (Set.range v)) :
    ∃ j, v j ≠ 0 ∧ ∀ y : N, d (y : L) (v j) = 0 := by
  classical
  letI := Fintype.ofFinite J
  let H := C.compactCartanIntoLevi D.positiveElement
  let A := d H
  let wt (j : J) := (a j D.positiveElement).re
  let I := Finset.univ.filter (fun j ↦ v j ≠ 0)
  have hI : I.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image I wt hI
  let s := a j D.positiveElement
  let U := {c : ℂ | c.re ≤ s.re}
  let E := ⨆ c ∈ U, A.eigenspace c
  have hE : Submodule.span ℂ (Set.range v) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : v i = 0
    · rw [hi]
      exact E.zero_mem
    · have h' : a i D.positiveElement ∈ U :=
        hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h'
        (Module.End.mem_eigenspace_iff.mpr (he i D.positiveElement)))
  refine ⟨j, (Finset.mem_filter.mp hj).2, fun y ↦ ?_⟩
  let F : L →ₗ[ℂ] V := (LinearMap.applyₗ (v j)).comp d.toLinearMap
  have hkill : (⨆ c ∈ {c : ℂ | 0 < c.re}, (LieAlgebra.ad ℂ L H).eigenspace c) ≤
      LinearMap.ker F := by
    refine iSup₂_le fun c hc z hz ↦ ?_
    change d z (v j) = 0
    have hz' : ⁅H, z⁆ = c • z := Module.End.mem_eigenspace_iff.mp hz
    have hn : d z (v j) ∈ E := hE (hstable z _ (Submodule.subset_span ⟨j, rfl⟩))
    have hm : d z (v j) ∈ A.eigenspace (c + s) := by
      apply Module.End.mem_eigenspace_iff.mpr
      change d H (d z (v j)) = (c + s) • d z (v j)
      have hcomm := LinearMap.congr_fun (d.map_lie H z) (v j)
      rw [hz', map_smul, LinearMap.smul_apply] at hcomm
      change c • d z (v j) = d H (d z (v j)) - d z (d H (v j)) at hcomm
      have hH : d H (v j) = s • v j := he j D.positiveElement
      rw [hH, map_smul] at hcomm
      rw [add_smul]
      exact eq_add_of_sub_eq hcomm.symm
    have hcu : c + s ∉ U := by
      change ¬ (c + s).re ≤ s.re
      rw [Complex.add_re]
      exact not_le.mpr (lt_add_of_pos_left _ hc)
    exact Submodule.disjoint_def.mp (A.eigenspaces_iSupIndep.disjoint_biSup hcu) _ hm hn
  exact hkill (C.compactLeviPositive_le_eigenspaces y.property)

end ClassicalFPP.BottomLayerCartan
