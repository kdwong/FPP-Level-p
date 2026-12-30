import AlgebraicFPP.RelativeCochainDetection

/-! A single relative cochain detecting every scalar return through another type. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace ClassicalFPP

namespace LieCochain

/-- Vanishing in degree $n-1$ in the original complex suffices.
The same representative works simultaneously for all intermediate
complexes and all pairs of morphisms. -/
theorem cochain_scalar_of_class
    {K : CochainComplex (ModuleCat.{0} ℂ) ℕ} (n : ℕ)
    (hprev : ∀ i, i + 1 = n → ∀ y : K.X i, y = 0)
    (x : K.homology n) (hx : x ≠ 0) :
    ∃ z : K.X n, z ≠ 0 ∧
      ∀ {L : CochainComplex (ModuleCat.{0} ℂ) ℕ} (f : K ⟶ L) (g : L ⟶ K) (c : ℂ),
        HomologicalComplex.homologyMap g n (HomologicalComplex.homologyMap f n x) = c • x →
        g.f n (f.f n z) = c • z := by
  have hd : K.d (n - 1) n = 0 := by
    by_cases hn : n = 0
    · rw [hn]
      exact K.shape _ _ (by simp)
    letI : Subsingleton (K.X (n - 1)) :=
      ⟨fun u v ↦ (hprev _ (by omega) u).trans (hprev _ (by omega) v).symm⟩
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  have hindex : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  letI := K.isIso_homologyπ (n - 1) n hindex hd
  obtain ⟨y,rfl⟩ := ((ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance) x
  have hy : y ≠ 0 := fun h ↦ hx (by rw [h,map_zero])
  refine ⟨K.iCycles n y,?_,?_⟩
  · exact fun h ↦ hy (((ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance)
      (h.trans (map_zero _).symm))
  intro L f g c hc
  let u := HomologicalComplex.cyclesMap f n y
  have he : HomologicalComplex.cyclesMap g n u = c • y := by
    apply (ModuleCat.mono_iff_injective (K.homologyπ n)).mp inferInstance
    rw [map_smul]
    have e : L.homologyπ n u = HomologicalComplex.homologyMap f n (K.homologyπ n y) :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.homologyπ_naturality f n)) y).symm
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality g n)) u).symm.trans ?_
    change HomologicalComplex.homologyMap g n (L.homologyπ n u) = _
    rw [e,hc]
  have e : f.f n (K.iCycles n y) = L.iCycles n u :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i f n)) y).symm
  rw [e]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i g n)) u).symm.trans ?_
  change K.iCycles n (HomologicalComplex.cyclesMap g n u) = _
  rw [he,map_smul]

end LieCochain

end ClassicalFPP
