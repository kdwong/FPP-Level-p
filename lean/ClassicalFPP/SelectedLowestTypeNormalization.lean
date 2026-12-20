import ClassicalFPP.IsotypicProjection
import ClassicalFPP.HermitianComparison

noncomputable section

open Representation
open scoped TensorProduct InnerProductSpace MonoidAlgebra

namespace ClassicalFPP

variable {K F V : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V]

/-- The form on an independently selected subquotient has a real
normalization equal to the fixed compact inner product on its lowest type.
This supplies the normalization used in the Gram identity of Theorem 3.12. -/
theorem exists_normalized_selected_lowest_type
    {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ F]
    (μ : Representation ℂ K F) [IsIrreducible μ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (η : Representation ℂ K J) [IsSemisimpleRepresentation η]
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (hk : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (S : Subrepresentation ρ) (q : S.toRepresentation.IntertwiningMap η)
    (hq : Function.Surjective q) (f : μ.IntertwiningMap η) (hf : f ≠ 0)
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (hs : H.IsSymm) (hn : H.Nondegenerate)
    (hi : ∀ k x y, H (η k x) (η k y) = H x y) :
    ∃ (hU : isotypic μ ρ ≤ S.toSubmodule) (r : ℝ), r ≠ 0 ∧
      ∀ x y : isotypic μ ρ,
        ((r : ℂ) • H) (q ⟨x, hU x.property⟩) (q ⟨y, hU y.property⟩) = ⟪x.val, y.val⟫_ℂ := by
  let incl : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  have : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  have : IsSemisimpleModule ℂ[K] S.toRepresentation.asModule :=
    IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ incl) Subtype.val_injective
  have hlift (h : μ.IntertwiningMap η) : ∃ g : μ.IntertwiningMap S.toRepresentation, q.comp g = h := by
    obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property
      (IntertwiningMap.equivLinearMapAsModule _ _ q) hq (IntertwiningMap.equivLinearMapAsModule _ _ h)
    exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm g,
      IntertwiningMap.ext (LinearMap.ext fun u ↦ LinearMap.congr_fun hg u)⟩
  obtain ⟨g, hg⟩ := hlift f
  let j := incl.comp g
  have hqg (u : F) : q (g u) = f u := DFunLike.congr_fun hg u
  have hj : j ≠ 0 := by
    intro hz
    apply hf
    ext u
    change f u = 0
    rw [← hqg, show g u = 0 from Subtype.ext (DFunLike.congr_fun hz u), map_zero]
  have hsrc := isotypic_eq_range_of_multiplicity_one μ ρ j hj hm
  have hmul (h : μ.IntertwiningMap η) : ∃ c : ℂ, c • f = h := by
    obtain ⟨g', hg'⟩ := hlift h
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp hm (incl.comp g')
    refine ⟨c, ?_⟩
    ext u
    change c • f u = h u
    have hu : c • g u = g' u := Subtype.ext (DFunLike.congr_fun hc u)
    rw [← hqg, ← map_smul, hu]
    exact DFunLike.congr_fun hg' u
  have hmη : Module.finrank ℂ (μ.IntertwiningMap η) = 1 :=
    (finrank_eq_one_iff_of_nonzero' f hf).mpr hmul
  have htar := isotypic_eq_range_of_multiplicity_one μ η f hf hmη
  let b := ((innerₛₗ (𝕜 := ℂ) (E := V)).comp j.toLinearMap).compl₂ j.toLinearMap
  have hbs : b.IsSymm := ⟨fun x y ↦ inner_conj_symm (𝕜 := ℂ) (j y) (j x)⟩
  have hjinj := (IsIrreducible.injective_or_eq_zero j).resolve_right hj
  have hpos (u : F) (hu : u ≠ 0) : 0 < (b u u).re := by
    change 0 < (⟪j u, j u⟫_ℂ).re
    simpa only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex] using
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun hz ↦ hu (hjinj (hz.trans (map_zero j).symm))))
  have hbinv (k : K) (u v : F) : b (μ k u) (μ k v) = b u v := by
    change ⟪j (μ k u), j (μ k v)⟫_ℂ = ⟪j u, j v⟫_ℂ
    rw [j.isIntertwining, j.isIntertwining, hk]
  have hnd := isotypic_nondegenerate_of_positive_reference μ η b hbs hpos hbinv H hn hs hi
  let B := (H.comp f.toLinearMap).compl₂ f.toLinearMap
  have hbsep : B.SeparatingLeft := by
    intro u hu
    apply (IsIrreducible.injective_or_eq_zero f).resolve_right hf
    have he := hnd.1 ⟨f u, ⟨f ⊗ₜ[ℂ] u, rfl⟩⟩ (fun y ↦ by
      have hy : y.val ∈ f.toLinearMap.range := by rw [← htar]; exact y.property
      obtain ⟨v, hv⟩ := hy
      change H (f u) y.val = 0
      rw [← hv]
      exact hu v)
    exact (congrArg Subtype.val he).trans (map_zero f).symm
  have hB : B ≠ 0 := by
    intro hz
    have : Nontrivial F := IsSimpleModule.nontrivial ℂ[K] μ.asModule
    obtain ⟨u, hu⟩ := exists_ne (0 : F)
    exact hu (hbsep u (by rw [hz]; intro; rfl))
  obtain ⟨r, hr, he⟩ := exists_real_normalization_on_compact_type μ b B hbs hpos hbinv
    ⟨fun u v ↦ hs.eq (f u) (f v)⟩ (fun k u v ↦ by
      change H (f (μ k u)) (f (μ k v)) = H (f u) (f v)
      rw [f.isIntertwining, f.isIntertwining, hi]) hB
  have hU : isotypic μ ρ ≤ S.toSubmodule := by
    rw [hsrc]
    rintro _ ⟨u, rfl⟩
    exact (g u).property
  refine ⟨hU, r, hr, fun x y ↦ ?_⟩
  have hx : x.val ∈ j.toLinearMap.range := by rw [← hsrc]; exact x.property
  have hy : y.val ∈ j.toLinearMap.range := by rw [← hsrc]; exact y.property
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  have heq (w : F) (z : isotypic μ ρ) (hw : j w = z.val) : q ⟨z, hU z.property⟩ = f w :=
    (congrArg q (Subtype.ext hw.symm)).trans (hqg w)
  change (r : ℂ) • H (q ⟨x, hU x.property⟩) (q ⟨y, hU y.property⟩) = _
  rw [heq u x hu, heq v y hv, ← hu, ← hv]
  exact LinearMap.congr_fun (LinearMap.congr_fun he u) v

end ClassicalFPP
