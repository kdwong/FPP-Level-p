import ClassicalFPP.CompactFreeMixedCohomology
import ClassicalFPP.CompactRelativeMixedExtension
import ClassicalFPP.RelativePairCochainReindex
import ClassicalFPP.FilteredExactness

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "N" => P.k.comap Q.u.incl
local notation "L" => Q.q.comap P.k.incl
local notation "H" => Q.compactLeviTangent hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hFull" => Q.compactLeviTangentPair_full hC hB
local notation "C" => relativePairCochains H MPair HPair hbr hadj hB hinc hder Y
local notation "F" => relativePairCochainFiltration H MPair HPair hbr hadj hB hinc hder Y (L)
local notation "d" => relativePairCochainDifferential H MPair HPair hbr hadj hB hinc hder Y hFull
local notation "R" => relativePairCochainReindex H MPair HPair hbr hadj hB hinc hder Y
local notation "A" => mixedQuotientCochainAction (L) Q.compactRadicalInParabolic Y.action

private abbrev relativeVanishingQuotient := P.k ⧸ (Q.q.comap P.k.incl).toSubmodule
local notation "T" => relativeVanishingQuotient Q
private abbrev compactNilradicalBracket : N →ₗ[ℂ] N →ₗ[ℂ] N := (LieAlgebra.ad ℂ N).toLinearMap
local notation "b" => compactNilradicalBracket Q

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact relative filtered cocycle restricts to an ordinary nilradical cocycle. -/
theorem compactRelativeCochain_mixed_closed
    (s : T →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y)
    (a r : ℕ) (f : C (a + r)) (hf : f ∈ F (a + r) r) (hz : d (a + r) f = 0) :
    differential (A r).toLinearMap b a
      (mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s a r f.val) = 0 := by
  have hd := Q.compactRelativeCochain_mixed_differential hC hB Y s hs a r f hf
  have hzero : ((d (a + r) f).val).domDomCongr (finCongr (Nat.add_right_comm a 1 r).symm) =
      (0 : Cochain P.k Y.V ((a + 1) + r)) := by
    rw [hz]
    rfl
  have hmzero := (mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s (a + 1) r
    (V := Y.V)).map_zero
  exact hd.symm.trans ((congrArg
    (mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s (a + 1) r)
    hzero).trans hmzero)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A relative cocycle with positive nilradical degree can be corrected into the
next transverse filtration term by an actual relative coboundary. -/
theorem compactRelativeCochain_correct_of_free
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free (UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)) Y.V)
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (s : T →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y)
    (a r : ℕ) (hn : a + r + 1 < Q.degree) (f : C (a + r + 1))
    (hf : f ∈ F (a + r + 1) r) (hz : d (a + r + 1) f = 0) :
    ∃ u : C (a + r), u ∈ F (a + r) r ∧ f - d (a + r) u ∈ F (a + r + 1) (r + 1) := by
  let h : a + r + 1 = (a + 1) + r := (Nat.add_right_comm a 1 r).symm
  let f' := R h f
  have hmem (p : ℕ) (v : C (a + r + 1)) : R h v ∈ F ((a + 1) + r) p ↔
      v ∈ F (a + r + 1) p :=
    relativePairCochainReindex_mem_filtration H MPair HPair hbr hadj hB hinc hder Y (L) h p v
  have hf' : f' ∈ F ((a + 1) + r) r := (hmem r f).mpr hf
  have hz' : d ((a + 1) + r) f' = 0 := by
    rw [relativePairCochainReindex_differential, hz, map_zero]
  let g := mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s (a + 1) r f'.val
  have hg := Q.compactRelativeCochain_mixed_closed hC hB Y s hs (a + 1) r f' hf' hz'
  have hinv := Q.compactRelativeCochain_mixed_invariant hC hB Y s hs (a + 1) r f' hf'
  obtain ⟨η, hηinv, hη⟩ := Q.compactMixed_invariant_primitive_of_free hC hB Y hfree
    integral hIntegral h₁ r a (by omega) g hinv hg
  obtain ⟨u, hu, huη⟩ := Q.exists_compactRelativeCochain_mixed_extension hC hB Y
    integral hIntegral h₁ s hs a r η hηinv
  refine ⟨u, hu, ?_⟩
  have hdu : mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s (a + 1) r
      (R h (d (a + r) u)).val = differential (A r).toLinearMap b a
        (mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s a r u.val) := by
    simpa only [relativePairCochainReindex_val] using
      Q.compactRelativeCochain_mixed_differential hC hB Y s hs a r u hu
  let m := (mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s (a + 1) r).comp
    ((C ((a + 1) + r)).subtype.comp (R h).toLinearMap)
  have hmf : m f = g := rfl
  have hmu : m (d (a + r) u) = g :=
    hdu.trans ((congrArg (differential (A r).toLinearMap b a) huη).trans hη)
  have hmixed : mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s (a + 1) r
      (R h (f - d (a + r) u)).val = 0 := by
    change m (f - d (a + r) u) = 0
    calc
      _ = m f - m (d (a + r) u) := m.map_sub _ _
      _ = g - g := congrArg₂ (fun x y ↦ x - y) hmf hmu
      _ = 0 := sub_self g
  have hdf : d (a + r) u ∈ F (a + r + 1) r :=
    relativePairCochainDifferential_mem_filtration H MPair HPair hbr hadj hB hinc hder Y (L) hFull
      (a + r) r hu
  have hfr := (hmem r (f - d (a + r) u)).mpr ((F (a + r + 1) r).sub_mem hf hdf)
  have hnext := (Q.compactRelativeCochain_mem_next_filtration_iff hC hB Y s hs
    (a := a + 1) (c := r) (R h (f - d (a + r) u)) hfr).mpr hmixed
  exact (hmem (r + 1) (f - d (a + r) u)).mp hnext

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- At nilradical degree zero, a closed relative cochain already belongs to the next filtration term. -/
theorem compactRelativeCochain_next_of_zero_nilradical_degree
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free (UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)) Y.V)
    (s : T →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y)
    (r : ℕ) (hpos : 0 < Q.degree) (f : C (0 + r))
    (hf : f ∈ F (0 + r) r) (hz : d (0 + r) f = 0) : f ∈ F (0 + r) (r + 1) := by
  let g := mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s 0 r f.val
  have hg := Q.compactRelativeCochain_mixed_closed hC hB Y s hs 0 r f hf hz
  have hinj := (Q.compactMixed_cochains_exact_of_free hC Y hfree r).2 hpos
  have hzero : g = 0 := hinj (hg.trans (differential (A r).toLinearMap b 0).map_zero.symm)
  exact (Q.compactRelativeCochain_mem_next_filtration_iff hC hB Y s hs
    (a := 0) (c := r) f hf).mpr hzero

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact relative cochain complex with a coefficient free over the
compact nilradical is exact in every positive degree below the induction degree. -/
theorem compactRelativeCochains_exact_of_free
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free (UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)) Y.V)
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (n : ℕ) (hn : n + 1 < Q.degree) :
    Function.Exact (d n) (d (n + 1)) := by
  obtain ⟨s, hs⟩ := (L).toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (L).toSubmodule.mkQ_surjective)
  have hsection (y : T) : (L).toSubmodule.mkQ (s y) = y := LinearMap.congr_fun hs y
  apply exact_of_finite_descendingFiltration (fun p ↦ F (n + 1) p) (d n) (d (n + 1))
    (relativePairCochainDifferential_comp_zero H MPair HPair hbr hadj hB hinc hder Y hFull n)
    (n + 2) (relativePairCochainFiltration_zero H MPair HPair hbr hadj hB hinc hder Y (L) (n + 1))
    (relativePairCochainFiltration_eq_bot_of_gt H MPair HPair hbr hadj hB hinc hder Y (L) (by omega))
  intro p hp f hf hz
  by_cases hpn : p ≤ n
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hpn
    have heq : n = a + p := by omega
    clear ha
    subst n
    obtain ⟨u, _, hu⟩ := Q.compactRelativeCochain_correct_of_free hC hB Y hfree
      integral hIntegral h₁ s hsection a p hn f hf hz
    exact ⟨u, hu⟩
  · have heq : p = n + 1 := by omega
    subst p
    let h : n + 1 = 0 + (n + 1) := (Nat.zero_add (n + 1)).symm
    let f' := R h f
    have hmem (v : ℕ) : f' ∈ F (0 + (n + 1)) v ↔ f ∈ F (n + 1) v :=
      relativePairCochainReindex_mem_filtration H MPair HPair hbr hadj hB hinc hder Y (L) h v f
    have hz' : d (0 + (n + 1)) f' = 0 := by
      rw [relativePairCochainReindex_differential, hz, map_zero]
    have hnext := Q.compactRelativeCochain_next_of_zero_nilradical_degree hC hB Y hfree
      s hsection (n + 1) (by omega) f' ((hmem (n + 1)).mpr hf) hz'
    refine ⟨0, ?_⟩
    simpa only [map_zero, sub_zero] using (hmem (n + 1 + 1)).mp hnext

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero compact relative differential is injective when the induction degree is positive. -/
theorem compactRelativeCochain_zero_injective_of_free
    (hfree : letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
      Module.Free (UniversalEnvelopingAlgebra ℂ (P.k.comap Q.u.incl)) Y.V)
    (hpos : 0 < Q.degree) : Function.Injective (d 0) := by
  obtain ⟨s, hs⟩ := (L).toSubmodule.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (L).toSubmodule.mkQ_surjective)
  have hsection (y : T) : (L).toSubmodule.mkQ (s y) = y := LinearMap.congr_fun hs y
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hF : f ∈ F 0 0 := by
    rw [relativePairCochainFiltration_zero]
    exact Submodule.mem_top
  have hnext := Q.compactRelativeCochain_next_of_zero_nilradical_degree hC hB Y hfree
    s hsection 0 hpos f hF hf
  have hbot : F 0 1 = ⊥ := relativePairCochainFiltration_eq_bot_of_gt
    H MPair HPair hbr hadj hB hinc hder Y (L) (by decide)
  rw [hbot] at hnext
  exact hnext

end ClassicalFPP.ProperThetaStableParabolic
