import ClassicalFPP.CompactDerivedCoroot
import ClassicalFPP.DominantCharacter
import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.StrictHalfSum
import ClassicalFPP.WeylHalfSumInversions
import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.RestrictedPositiveRootMultiplicity

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "K" => P.k
local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "inclD" => PositiveCartan.derivedCartanIncl D.h

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
local instance : IsKilling ℂ S := isKilling_derivedSeries

set_option maxHeartbeats 5700000 in
/-- A compact Weyl comparison of shifted weights changes the twice-shifted
norm by subtraction of the compact inversion roots, all of which have
strictly positive parabolic degree. -/
private theorem exists_compactInversionSet_norm_eq_and_dominant (γ ν : C.Weight)
    (w : (IsKilling.rootSystem (b)).weylGroup)
    (hw : let R := IsKilling.rootSystem (b)
      (ν + D.rho).comp (inclD) = w.val.weightEquiv R R ((γ + D.rho).comp (inclD)))
    (hz : ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = γ x)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hν : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (ν (D.coroot α)).re) :
    ∃ t : Finset D.h.root, (∀ α ∈ t, 0 < (α.1 C.compactGrading).re) ∧
      (let v := ν + 2 • D.rho - ∑ α ∈ t, α.1.toLinear
       D.weightForm v v = D.cost γ) ∧ (t = ∅ → γ = ν) ∧
      ((∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
        0 ≤ (ν (D.coroot α)).re) → t = ∅) ∧
      (C.IsRealWeight (ν + D.rho) →
        D.cost ν ≤ D.cost γ ∧ (D.cost ν = D.cost γ → t = ∅)) := by
  classical
  obtain ⟨Hₛ, e, he, heH⟩ := PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  let A : PositiveCartan S := ⟨(b), Hₛ, fun β ↦ by
    obtain ⟨α, rfl⟩ := e.surjective β
    rw [heH]
    exact D.regular α⟩
  let R := IsKilling.rootSystem (b)
  let Bₛ : R.Base := A.rootBase
  let L := w.val.weightEquiv R R
  let p (β : (b).root) : Prop := Bₛ.IsPos β
  have hpos (α : D.h.root) : p (e α) ↔ 0 < (α.1 D.positiveElement).re := by
    change A.rootBase.IsPos (e α) ↔ _
    rw [A.rootBase_isPos_iff, show A.positiveElement = Hₛ from rfl, heH]
  let V := Finset.univ.filter (fun β : (b).root ↦ p β ∧ ¬ p ((R.weylGroupToPerm w).symm β))
  let t := V.map e.symm.toEmbedding
  have hroot (α : D.h.root) : α.1.toLinear.comp (inclD) = R.root (e α) :=
    LinearMap.ext fun x ↦ (he α x).symm
  have hcor (α : D.h.root) : D.coroot α = (inclD) (R.coroot (e α)) :=
    D.coroot_eq_derivedCoroot α (e α) (he α)
  have hρ : D.rho.comp (inclD) = (1 / 2 : ℂ) • ∑ β ∈ Finset.univ.filter p, R.root β := by
    apply LinearMap.ext
    intro x
    unfold CompactWeightData.rho
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_filter]
    congr 1
    apply Fintype.sum_equiv e
    intro α
    by_cases ha : p (e α)
    · rw [if_pos ((hpos α).mp ha), if_pos ha]
      exact LinearMap.congr_fun (hroot α) x
    · rw [if_neg (fun h ↦ ha ((hpos α).mpr h)), if_neg ha]
      rfl
  have hρpos (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
      0 < (D.rho (D.coroot α)).re := by
    rw [hcor]
    change 0 < (R.coroot' (e α) (D.rho.comp (inclD))).re
    rw [hρ]
    exact pairing_positive_halfSum R Bₛ (e α) ((hpos α).mpr ha)
  have hsum : (∑ α ∈ t, α.1.toLinear).comp (inclD) = ∑ β ∈ V, R.root β := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, t, Finset.sum_map]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have h := LinearMap.congr_fun (hroot (e.symm β)) x
    simpa only [Equiv.coe_toEmbedding, LinearMap.comp_apply, e.apply_symm_apply] using h
  have hinv : D.rho.comp (inclD) - L (D.rho.comp (inclD)) = ∑ β ∈ V, R.root β := by
    rw [hρ]
    exact sub_weyl_positiveRootHalfSum R Bₛ w
  have hneginv (α : D.h.root) (hα : α ∈ t) :
      0 < (α.1 D.positiveElement).re ∧ ((ν + D.rho) (D.coroot α)).re < 0 := by
    obtain ⟨β, hβ, hαβ⟩ := Finset.mem_map.mp hα
    have hpair : e α = β := by
      rw [← hαβ]
      exact e.apply_symm_apply β
    have hβp := (Finset.mem_filter.mp hβ).2
    have ha : 0 < (α.1 D.positiveElement).re := (hpos α).mp (hpair.symm ▸ hβp.1)
    have hg β (hβ : Bₛ.IsPos β) : 0 < (R.coroot' β ((γ + D.rho).comp (inclD))).re := by
      obtain ⟨a, rfl⟩ := e.surjective β
      change 0 < ((γ + D.rho) ((inclD) (R.coroot (e a)))).re
      rw [← hcor]
      have ha := (hpos a).mp hβ
      rw [LinearMap.add_apply, Complex.add_re]
      exact add_pos_of_nonneg_of_pos (hγ a ha) (hρpos a ha)
    have hn := pairing_neg_of_weyl_inverse_negative R Bₛ w _ hg β hβp.2
    change (R.coroot' β (L ((γ + D.rho).comp (inclD)))).re < 0 at hn
    rw [show L ((γ + D.rho).comp (inclD)) = (ν + D.rho).comp (inclD) from hw.symm,
      ← hpair] at hn
    change ((ν + D.rho) ((inclD) (R.coroot (e α)))).re < 0 at hn
    rw [← hcor] at hn
    exact ⟨ha, hn⟩
  let u : C.Weight := ∑ α ∈ t, α.1.toLinear
  have huz (x : D.h) (hx : (x : K) ∈ center ℂ K) : u x = 0 := by
    simp only [u, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun α _ ↦ root_apply_center_eq_zero D.h α x hx
  have hcost : D.weightForm (ν + 2 • D.rho - u) (ν + 2 • D.rho - u) = D.cost γ := by
    let v := ν + 2 • D.rho - u
    have hv : v.comp (inclD) = L ((γ + 2 • D.rho).comp (inclD)) := by
      have hshift : D.rho.comp (inclD) - ∑ β ∈ V, R.root β = L (D.rho.comp (inclD)) := by
        rw [← hinv]
        abel
      calc
        v.comp (inclD) = (ν + D.rho).comp (inclD) +
            (D.rho.comp (inclD) - ∑ β ∈ V, R.root β) := by
          dsimp only [v, u]
          rw [LinearMap.sub_comp, two_nsmul, LinearMap.add_comp, LinearMap.add_comp,
            LinearMap.add_comp, hsum]
          abel
        _ = L ((γ + D.rho).comp (inclD)) + L (D.rho.comp (inclD)) := by rw [hw, hshift]
        _ = _ := by
          rw [← map_add, ← LinearMap.add_comp]
          have hg : γ + D.rho + D.rho = γ + 2 • D.rho := by rw [two_nsmul, add_assoc]
          exact congrArg (fun x : C.Weight ↦ L (x.comp (inclD))) hg
    have hvz (x : D.h) (hx : (x : K) ∈ center ℂ K) : v x = (γ + 2 • D.rho) x := by
      simp only [v, LinearMap.sub_apply, LinearMap.add_apply, huz x hx, sub_zero, hz x hx]
    exact D.weightNorm_eq_of_derivedWeyl (γ + 2 • D.rho) v w hv hvz
  refine ⟨t, ?_, hcost, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨ha, hn⟩ := hneginv α hα
    by_contra! hg
    have hzero : α.1 C.compactGrading = 0 := by
      by_contra hnz
      exact hg.not_gt ((C.compactPositive_grading_pos_iff α).mpr ⟨ha, hnz⟩)
    rw [LinearMap.add_apply, Complex.add_re] at hn
    exact (add_pos_of_nonneg_of_pos (hν α ha hzero) (hρpos α ha)).not_gt hn
  · intro ht
    have hV : V = ∅ := by
      have hmap : V.map e.symm.toEmbedding = ∅ := ht
      exact Finset.map_eq_empty.mp hmap
    have hfixed : L (D.rho.comp (inclD)) = D.rho.comp (inclD) := by
      rw [hV, Finset.sum_empty, sub_eq_zero] at hinv
      exact hinv.symm
    have hw₁ : w = 1 := by
      refine weyl_eq_one_of_strictly_dominant_translate R Bₛ (x := D.rho.comp (inclD)) ?_ w ?_
      · intro β hβ
        rw [hρ]
        exact pairing_positive_halfSum R Bₛ β (Bₛ.isPos_of_mem_support hβ)
      · intro β hβ
        change 0 ≤ (R.coroot' β (L (D.rho.comp (inclD)))).re
        rw [hfixed, hρ]
        exact (pairing_positive_halfSum R Bₛ β (Bₛ.isPos_of_mem_support hβ)).le
    have hder : ν.comp (inclD) = γ.comp (inclD) := by
      change (ν + D.rho).comp (inclD) = w • ((γ + D.rho).comp (inclD)) at hw
      rw [hw₁, one_smul, LinearMap.add_comp, LinearMap.add_comp] at hw
      exact add_right_cancel hw
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz', y, hy, hxy⟩ := exists_mem_center_add_mem_cartan_comap D.h (S)
      center_sup_derived_toSubmodule x
    let z₀ : D.h := ⟨z, center_le_of_isCartanSubalgebra D.h hz'⟩
    let y₀ : b := ⟨y, hy⟩
    have hsum : x = z₀ + (inclD) y₀ := Subtype.ext hxy
    have hy₀ : ν ((inclD) y₀) = γ ((inclD) y₀) := LinearMap.congr_fun hder y₀
    rw [hsum, map_add, map_add, hz z₀ hz', hy₀]


  · intro hdom
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro α hα
    obtain ⟨ha, hn⟩ := hneginv α hα
    rw [LinearMap.add_apply, Complex.add_re] at hn
    exact (add_pos_of_nonneg_of_pos (hdom α ha) (hρpos α ha)).not_gt hn
  · intro hreal
    have hρw : (D.rho - u).comp (inclD) = L (D.rho.comp (inclD)) := by
      rw [LinearMap.sub_comp, show u.comp (inclD) = ∑ β ∈ V, R.root β from hsum, ← hinv]
      abel
    have hρn := D.weightNorm_eq_of_derivedWeyl D.rho (D.rho - u) w hρw
      (fun x hx ↦ by simp only [LinearMap.sub_apply, huz x hx, sub_zero])
    have hgap : D.cost γ - D.cost ν = -2 * D.weightForm (ν + D.rho) u := by
      rw [← hcost]
      change D.weightForm (ν + 2 • D.rho - u) (ν + 2 • D.rho - u) -
        D.weightForm (ν + 2 • D.rho) (ν + 2 • D.rho) = _
      simp only [two_nsmul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
        D.symmetric.eq u ν, D.symmetric.eq u D.rho] at hρn ⊢
      linarith
    have hneg (α : D.h.root) (hα : α ∈ t) :
        D.weightForm (ν + D.rho) α.1.toLinear < 0 := by
      have hn := (hneginv α hα).2
      have hroot : α.1.toLinear ≠ 0 := by
        intro hz
        have he := LinearMap.congr_fun hz D.positiveElement
        change α.1 D.positiveElement = 0 at he
        exact D.regular α (by rw [he, Complex.zero_re])
      have he := C.compact_weightForm_root_eq_coroot (ν + D.rho) α
        (C.realWeight_compactCoroot_real _ hreal α)
      have hm := mul_neg_of_neg_of_pos hn (D.positive _ hroot)
      linarith
    have hsum' : D.weightForm (ν + D.rho) u =
        ∑ α ∈ t, D.weightForm (ν + D.rho) α.1.toLinear := map_sum (D.weightForm (ν + D.rho)) _ _
    constructor
    · have hn : (∑ α ∈ t, D.weightForm (ν + D.rho) α.1.toLinear) ≤ 0 :=
        Finset.sum_nonpos (fun α hα ↦ (hneg α hα).le)
      rw [hsum'] at hgap
      linarith
    · intro heq
      by_contra hne
      obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hn : (∑ β ∈ t, D.weightForm (ν + D.rho) β.1.toLinear) <
          ∑ _β ∈ t, (0 : ℝ) :=
        Finset.sum_lt_sum (fun β hβ ↦ (hneg β hβ).le) ⟨α, hα, hneg α hα⟩
      simp only [Finset.sum_const_zero] at hn
      rw [hsum'] at hgap
      linarith

/-- The compact inversion roots give the exact change of shifted norm.
If there are no inversion roots, the two weights agree. -/
theorem exists_compactInversionSet_norm_eq_and_empty (γ ν : C.Weight)
    (w : (IsKilling.rootSystem (b)).weylGroup)
    (hw : let R := IsKilling.rootSystem (b)
      (ν + D.rho).comp (inclD) = w.val.weightEquiv R R ((γ + D.rho).comp (inclD)))
    (hz : ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = γ x)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hν : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (ν (D.coroot α)).re) :
    ∃ t : Finset D.h.root, (∀ α ∈ t, 0 < (α.1 C.compactGrading).re) ∧
      (let v := ν + 2 • D.rho - ∑ α ∈ t, α.1.toLinear
       D.weightForm v v = D.cost γ) ∧ (t = ∅ → γ = ν) := by
  obtain ⟨t, ht, he, hzero, _, _⟩ :=
    C.exists_compactInversionSet_norm_eq_and_dominant γ ν w hw hz hγ hν
  exact ⟨t, ht, he, hzero⟩

/-- Two weights dominant for the ambient compact chamber which have
Weyl-conjugate rho shifts and agree on the compact centre are equal. -/
theorem compactDominant_eq_of_shiftedWeylOrbit (γ ν : C.Weight)
    (w : (IsKilling.rootSystem (b)).weylGroup)
    (hw : let R := IsKilling.rootSystem (b)
      (ν + D.rho).comp (inclD) = w.val.weightEquiv R R ((γ + D.rho).comp (inclD)))
    (hz : ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = γ x)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hν : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (ν (D.coroot α)).re) :
    γ = ν := by
  obtain ⟨_, _, _, he, hzero, _⟩ := C.exists_compactInversionSet_norm_eq_and_dominant
    γ ν w hw hz hγ (fun α ha _ ↦ hν α ha)
  exact he (hzero hν)

/-- Moving a real compact weight to the dominant chamber by the shifted
Weyl action increases the squared Vogan norm, strictly unless the weight
already equals the dominant representative. -/
theorem compactCost_le_of_shiftedWeylOrbit (γ ν : C.Weight)
    (w : (IsKilling.rootSystem (b)).weylGroup)
    (hw : let R := IsKilling.rootSystem (b)
      (ν + D.rho).comp (inclD) = w.val.weightEquiv R R ((γ + D.rho).comp (inclD)))
    (hz : ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = γ x)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hν : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (ν (D.coroot α)).re)
    (hreal : C.IsRealWeight (ν + D.rho)) :
    D.cost ν ≤ D.cost γ ∧ (D.cost ν = D.cost γ → γ = ν) := by
  obtain ⟨_, _, _, he, _, hcost⟩ := C.exists_compactInversionSet_norm_eq_and_dominant
    γ ν w hw hz hγ hν
  obtain ⟨hle, heq⟩ := hcost hreal
  exact ⟨hle, fun h ↦ he (heq h)⟩

/-- The norm comparison after subtracting the compact inversion roots. -/
theorem exists_compactInversionSet_norm_eq (γ ν : C.Weight)
    (w : (IsKilling.rootSystem (b)).weylGroup)
    (hw : let R := IsKilling.rootSystem (b)
      (ν + D.rho).comp (inclD) = w.val.weightEquiv R R ((γ + D.rho).comp (inclD)))
    (hz : ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = γ x)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hν : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (ν (D.coroot α)).re) :
    ∃ t : Finset D.h.root, (∀ α ∈ t, 0 < (α.1 C.compactGrading).re) ∧
      (let v := ν + 2 • D.rho - ∑ α ∈ t, α.1.toLinear
       D.weightForm v v = D.cost γ) := by
  obtain ⟨t, ht, he, _⟩ := C.exists_compactInversionSet_norm_eq_and_empty γ ν w hw hz hγ hν
  exact ⟨t, ht, he⟩

end ClassicalFPP.BottomLayerCartan
