import AlgebraicFPP.CompactEigenLift
import ClassicalFPP.PairComplex
import SharedGK.Subquotients.Subobjects

/-! Passage to a subquotient containing a unique compact character. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}

/-- A property which passes from the middle term to at least one
end of each short exact sequence, and which forces a given compact
character, passes to every subquotient containing that character
when its multiplicity in the original object is one. -/
theorem transfer_to_unique_line
    (hred : IsLinearlyReductive.{0} A) (χ : g → ℂ)
    (p : Representations.{0} P → Prop)
    (he : ∀ U Y W : Representations.{0} P, ∀ (j : U ⟶ Y) (f : Y ⟶ W) (e : j ≫ f = 0),
      (ShortComplex.mk j f e).ShortExact → Function.Injective (linearMap j) →
        Function.Surjective (linearMap f) → p Y → p U ∨ p W)
    (hp : ∀ Y, p Y → ∃ v : Y.V, v ≠ 0 ∧ Y.CompactEigen χ v)
    (hz : p Z)
    (hu : ∀ v w, v ≠ 0 → Z.CompactEigen χ v → Z.CompactEigen χ w → ∃ a : ℂ, w = a • v)
    {J : Representations.{0} P} (hs : Representations.IsSubquotient J Z)
    {v : J.V} (hv : v ≠ 0) (hv' : J.CompactEigen χ v) : p J := by
  obtain ⟨U,i,q,hi,hq⟩ := hs
  obtain ⟨u,huv,hu'⟩ := hv'.lift hred q hq
  have hn : linearMap i u ≠ 0 := by
    intro h
    apply hv
    rw [← huv,hi (h.trans (map_zero _).symm),map_zero]
  have hline (w : Z.V) := hu _ w hn (hu'.map i)
  let S := ShortComplex.mk i (cokernelProjection i) (comp_cokernelProjection i)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' ((shortComplex_exact_iff_range S).mpr
      (ker_cokernelProjection i).symm) (mono_of_injective i hi)
      (epi_of_surjective _ (cokernelProjection_surjective i))
  have hpU : p U := by
    refine (he _ _ _ i _ (comp_cokernelProjection i) hS hi
      (cokernelProjection_surjective i) hz).resolve_right ?_
    intro h
    obtain ⟨w,hw,hw'⟩ := hp _ h
    obtain ⟨z,hz',hz₀⟩ := hw'.lift hred _ (cokernelProjection_surjective i)
    obtain ⟨a,ha⟩ := hline z hz₀
    apply hw
    rw [← hz',← LinearMap.mem_ker,ker_cokernelProjection i]
    exact ⟨a • u,by rw [map_smul,ha]⟩
  let E := ShortComplex.mk (kernelInclusion q) q (kernelInclusion_comp q)
  have hE : E.ShortExact :=
    ShortComplex.ShortExact.mk' ((shortComplex_exact_iff_range E).mpr
      (range_kernelInclusion q)) (mono_of_injective _ (kernelInclusion_injective q))
      (epi_of_surjective q hq)
  refine (he _ _ _ _ q (kernelInclusion_comp q) hE (kernelInclusion_injective q) hq hpU).resolve_left ?_
  intro h
  obtain ⟨w,hw,hw'⟩ := hp _ h
  let k := kernelInclusion q
  obtain ⟨a,ha⟩ := hline _ ((hw'.map k).map i)
  have hk : linearMap k w = a • u := hi (ha.trans (map_smul _ _ _).symm)
  have h₀ : linearMap k w ∈ LinearMap.ker (linearMap q) := by
    rw [← range_kernelInclusion q]
    exact ⟨w,rfl⟩
  rw [LinearMap.mem_ker,hk,map_smul,huv] at h₀
  have ha₀ := (smul_eq_zero.mp h₀).resolve_right hv
  apply hw
  apply kernelInclusion_injective q
  change linearMap k w = linearMap k 0
  rw [hk,ha₀,zero_smul,map_zero]

end Representations

end ClassicalFPP
