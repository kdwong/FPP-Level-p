import ClassicalFPP.LowestTypeShiftDominance
import ClassicalFPP.CompactDerivedCoroot
import ClassicalFPP.FiniteCompactRestrictionLift
import ClassicalFPP.RationalCompactRootSum
import ClassicalFPP.BottomLayerResidualShift
import ClassicalFPP.CompactHighestGrading

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => Q.C.rootSystem
local notation "Φ" => Q.C.h.root
local notation "B₀" => D.weightForm

set_option backward.isDefEq.respectTransparency false in
/-- Each compact root is the restriction of a full root. -/
theorem exists_full_root_restricting_to_compact (γ : D.h.root) :
    ∃ α : Φ, C.root α = γ.1.toLinear := by
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket γ
  have hy : ((y : P.k) : 𝔤) ≠ 0 := by
    intro h
    have hy₀ : (y : P.k) = 0 := Subtype.ext h
    rw [hy₀, lie_zero] at hxy
    have hc : D.coroot γ = 0 := Subtype.ext hxy.symm
    have hγ := D.coroot_normalized γ
    rw [hc, ← LieModule.Weight.toLinear_apply, map_zero] at hγ
    norm_num at hγ
  let K := killingForm ℂ 𝔤
  obtain ⟨ν, v, hv, hpair⟩ :
      ∃ ν : LieModule.Weight ℂ Q.C.h 𝔤, ∃ v ∈ rootSpace Q.C.h (ν : Q.C.h → ℂ),
        K (y : 𝔤) v ≠ 0 := by
    by_contra! h
    apply hy
    apply (IsKilling.killingForm_nondegenerate ℂ 𝔤).1
    intro z
    have hz (ν : LieModule.Weight ℂ Q.C.h 𝔤) :
        (rootSpace Q.C.h (ν : Q.C.h → ℂ)).toSubmodule ≤ (K (y : 𝔤)).ker :=
      fun v hv ↦ LinearMap.mem_ker.mpr (h ν v hv)
    have htop : (⊤ : Submodule ℂ 𝔤) ≤ (K (y : 𝔤)).ker := by
      rw [← LieSubmodule.top_toSubmodule (L := Q.C.h),
        ← iSup_genWeightSpace_eq_top' ℂ Q.C.h 𝔤, LieSubmodule.iSup_toSubmodule]
      exact iSup_le hz
    exact LinearMap.mem_ker.mp (htop Submodule.mem_top)
  have hν (H : D.h) : ν (C.includeCompact H) = γ.1 H := by
    have h₁ := congrArg P.k.incl (C.compactRootSpace_lie_eq_smul (-γ.1.toLinear) y.property H)
    change ⁅((H : P.k) : 𝔤), (y : 𝔤)⁆ = -(γ.1 H) • (y : 𝔤) at h₁
    have h₂ : ⁅(C.includeCompact H : 𝔤), v⁆ = ν (C.includeCompact H) • v :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hv (C.includeCompact H)
    have h := traceForm_apply_lie_apply' ℂ 𝔤 𝔤 (C.includeCompact H : 𝔤) (y : 𝔤) v
    change K ⁅(C.includeCompact H : 𝔤), (y : 𝔤)⁆ v =
      -K (y : 𝔤) ⁅(C.includeCompact H : 𝔤), v⁆ at h
    rw [h₂, C.include_eq, h₁, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul, neg_mul, neg_inj] at h
    exact (mul_right_cancel₀ hpair h).symm
  have hn : ν.IsNonZero := by
    intro he
    have hz := congrFun he (C.includeCompact (D.coroot γ))
    rw [hν, D.coroot_normalized γ] at hz
    norm_num at hz
  let α : Φ := ⟨ν, by simpa [LieSubalgebra.root] using hn⟩
  exact ⟨α, LinearMap.ext hν⟩

theorem compact_weightForm_root_eq_coroot (x : C.Weight) (γ : D.h.root)
    (hx : (x (D.coroot γ)).im = 0) :
    2 * B₀ x γ.1.toLinear = (x (D.coroot γ)).re * B₀ γ.1.toLinear γ.1.toLinear := by
  let v := γ.1.toLinear
  have he : x (D.coroot γ) = ((x (D.coroot γ)).re : ℂ) :=
    Complex.ext rfl (hx.trans (Complex.ofReal_im _).symm)
  have h := D.reflection_invariant γ x v
  rw [show v (D.coroot γ) = 2 from D.coroot_normalized γ, he, two_smul,
    show v - (v + v) = -v by abel] at h
  change B₀ (x - (x (D.coroot γ)).re • v) (-v) = B₀ x v at h
  simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h
  linarith

private theorem restricted_coroot_root_value_le_two (α : Φ) :
    (((C.root α).comp C.projectCompact) ((R).coroot α)).re ≤ 2 := by
  let β := C.thetaRootPerm α
  have hswap : (R).pairing β α = (R).pairing α β := by
    change (R).root β ((R).coroot α) = (R).root α ((R).coroot β)
    rw [show (R).root β = ((R).root α).comp C.thetaCartan from C.thetaRootPerm_weight α,
      LinearMap.comp_apply, C.thetaCartan_coroot]
  have hi : (R).pairingIn ℤ β α = (R).pairingIn ℤ α β := by
    apply (FaithfulSMul.algebraMap_injective ℤ ℂ)
    simpa only [(R).algebraMap_pairingIn ℤ] using hswap
  have hbound : (R).pairingIn ℤ β α ≤ 2 := by
    have hm := (R).pairingIn_pairingIn_mem_set_of_isCrystallographic β α
    rw [← hi] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    omega
  have hbound' : ((R).root β ((R).coroot α)).re ≤ 2 := by
    change ((R).pairing β α).re ≤ 2
    rw [← (R).algebraMap_pairingIn ℤ]
    change (((R).pairingIn ℤ β α : ℤ) : ℂ).re ≤ 2
    rw [Complex.intCast_re]
    exact_mod_cast hbound
  rw [C.root_comp_projectCompact, LinearMap.smul_apply, LinearMap.add_apply,
    show (R).root α ((R).coroot α) = 2 from (R).root_coroot_two α, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, show (2 : ℂ).re = (2 : ℝ) by norm_num]
  linarith

/-- A full coroot value strictly above one gives a compact coroot value
strictly above one on the corresponding restricted compact root. -/
theorem compact_coroot_gt_one_of_full_coroot_gt_one (x : C.Weight) (hx : C.IsRealWeight x)
    (γ : D.h.root) (hreal : (x (D.coroot γ)).im = 0)
    (α : Φ) (he : C.root α = γ.1.toLinear)
    (hf : 1 < ((x.comp C.projectCompact) ((R).coroot α)).re) :
    1 < (x (D.coroot γ)).re := by
  let v := γ.1.toLinear
  let p := C.restrictedRootCorootScale α
  let q := ((v.comp C.projectCompact) ((R).coroot α)).re
  let t := ((x.comp C.projectCompact) ((R).coroot α)).re
  let s := (x (D.coroot γ)).re
  have hv : C.IsRealWeight v := by simpa only [he] using C.isRealWeight_root α
  have hp : 0 < p := C.restrictedRootCorootScale_pos α
  have hvv : B₀ v v = p * q := by
    simpa only [he] using C.weightForm_root_eq_coroot v hv α (C.realWeight_extension_coroot_real v hv α)
  have hxv : B₀ x v = p * t := by
    simpa only [he] using C.weightForm_root_eq_coroot x hx α (C.realWeight_extension_coroot_real x hx α)
  have hs := C.compact_weightForm_root_eq_coroot x γ hreal
  change 2 * B₀ x v = s * B₀ v v at hs
  rw [hvv, hxv] at hs
  have hst : 2 * t = s * q := mul_left_cancel₀ hp.ne' (by linear_combination hs)
  have hq : 0 < q := by
    have hv₀ : v ≠ 0 := by simpa only [he] using C.root_restrict_ne_zero α
    have h := D.positive v hv₀
    rw [hvv] at h
    exact pos_of_mul_pos_right h hp.le
  have hq' : q ≤ 2 := by simpa only [he] using C.restricted_coroot_root_value_le_two α
  by_contra! h
  have hsq := mul_le_mul_of_nonneg_right h hq.le
  have ht : 1 < t := hf
  linarith

/-- A Levi packet highest weight has a dominant determinant shift at
each ambient compact simple coroot of strictly positive parabolic
degree. The simple-coroot hypothesis is expressed by the value of the
compact half-sum. -/
theorem determinantShift_nonneg_at_outer_compactSimpleCoroot
    (E : FiniteCoalgebraDecomposition B)
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hξ : C.IsLeviLambdaA ξ («λ» - Q.rhoU.comp C.includeCompact))
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (γ : D.h.root) (hγ : 0 < (γ.1 C.compactGrading).re)
    (hρ : D.rho (D.coroot γ) = 1) :
    0 ≤ ((ξ + C.noncompactShift) (D.coroot γ)).re := by
  let μ := ξ + C.noncompactShift
  let x := μ + 2 • D.rho
  obtain ⟨α, hα⟩ := C.exists_full_root_restricting_to_compact γ
  have hg : 0 < ((R).root α Q.grading).re := by
    have he := LinearMap.congr_fun hα C.compactGrading
    change (R).root α (C.includeCompact C.compactGrading) = γ.1 C.compactGrading at he
    rwa [← C.grading_eq, he]
  obtain ⟨k, hk⟩ := C.determinantShift_integral_compactCoroot τ ξ hτ E γ
  have hcoroot : x (D.coroot γ) = ((k + 2 : ℤ) : ℂ) := by
    change ((ξ + C.noncompactShift) (D.coroot γ)) + ((2 • D.rho : C.Weight) (D.coroot γ)) = _
    rw [hk, two_nsmul, LinearMap.add_apply, hρ, Int.cast_add]
    norm_num
  have hreal : (x (D.coroot γ)).im = 0 := by rw [hcoroot, Complex.intCast_im]
  have hpacket := (C.isLambdaA_of_leviLambdaA_of_weightShift ξ μ «λ» hξ rfl «hλ» hq).1
  have hf := C.shifted_compactParameter_radical_coroot_gt_one ξ μ «λ» hξ rfl «hλ» hq α hg
  have hgt := C.compact_coroot_gt_one_of_full_coroot_gt_one x hpacket.1.1 γ hreal α hα hf
  have hgt' : (1 : ℤ) < k + 2 := by
    rw [hcoroot, Complex.intCast_re] at hgt
    exact_mod_cast hgt
  rw [hk, Complex.intCast_re]
  exact_mod_cast (show (0 : ℤ) ≤ k by omega)

set_option backward.isDefEq.respectTransparency false in
theorem determinantShift_nonneg_at_levi_compactCoroot
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (γ : D.h.root) (hγ : 0 < (γ.1 D.positiveElement).re)
    (hγg : γ.1 C.compactGrading = 0) :
    0 ≤ ((ξ + C.noncompactShift) (D.coroot γ)).re := by
  let hC := C.ambientPoints
  let j := (Q.compactLieAtLeviGroup hC).inclusion
  let G := C.includeCompact C.compactGrading
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket γ
  have hx (u : P.k) (hu : ⁅(G : 𝔤), (u : 𝔤)⁆ = 0) :
      ∃ a : AlgebraicGroupLieAlgebra ℂ B, j a = u := by
    have hle : (u : 𝔤) ∈ Q.l :=
      Q.mem_levi_iff_grading_lie_eq_zero.mpr (by simpa only [G, C.grading_eq] using hu)
    have hh : u ∈ (Q.compactLeviTangent hC).toSubmodule := by
      rw [Q.compactLeviTangent_toSubmodule hC]
      exact hle
    exact hh
  obtain ⟨e, he⟩ := hx x (by
    rw [C.include_eq]
    have h := C.compactRootSpace_lie_eq_smul γ.1.toLinear x.property C.compactGrading
    rw [LieModule.Weight.toLinear_apply, hγg, zero_smul] at h
    exact congrArg P.k.incl h)
  obtain ⟨f, hf⟩ := hx y (by
    rw [C.include_eq]
    have h := C.compactRootSpace_lie_eq_smul (-γ.1.toLinear) y.property C.compactGrading
    rw [LinearMap.neg_apply, LieModule.Weight.toLinear_apply, hγg, neg_zero, zero_smul] at h
    exact congrArg P.k.incl h)
  let t := C.tangent (D.coroot γ)
  have ht : j t = (D.coroot γ : P.k) := by
    apply Subtype.ext
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans
      ((DFunLike.congr_fun Q.levi_inclusion t).symm.trans (C.tangent_eq _))
  have ht₀ : t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    have hγc := D.coroot_normalized γ
    rw [show D.coroot γ = 0 from Subtype.ext ht.symm, ← LieModule.Weight.toLinear_apply, map_zero] at hγc
    norm_num at hγc
  have tri : IsSl2Triple t e f := by
    refine ⟨ht₀, ?_, ?_, ?_⟩
    · apply C.compactInclusion_injective
      change j ⁅e, f⁆ = j t
      rw [LieHom.map_lie, he, hf, ht, hxy]
    · apply C.compactInclusion_injective
      change j ⁅t, e⁆ = j (2 • e)
      rw [LieHom.map_lie, map_nsmul, ht, he]
      have hh := C.compactRootSpace_lie_eq_smul γ.1.toLinear x.property (D.coroot γ)
      rw [LieModule.Weight.toLinear_apply, D.coroot_normalized γ] at hh
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Nat.cast_smul_eq_nsmul] at hh
      exact hh
    · apply C.compactInclusion_injective
      change j ⁅t, f⁆ = j (-(2 • f))
      rw [LieHom.map_lie, map_neg, map_nsmul, ht, hf]
      have hh := C.compactRootSpace_lie_eq_smul (-γ.1.toLinear) y.property (D.coroot γ)
      rw [LinearMap.neg_apply, LieModule.Weight.toLinear_apply, D.coroot_normalized γ, neg_smul] at hh
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Nat.cast_smul_eq_nsmul] at hh
      exact hh
  let τ' := characterTwistLeviType (Q.noncompactDeterminantCharacter hC C.leviPoints) τ
  have hτ' : C.IsLeviHighestWeight τ' (ξ + C.noncompactShift) :=
    (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  letI := τ'.action
  let T := Fin τ'.dim → ℂ
  let act := RationalComodule.lieAction (B := B) T
  letI := LieRingModule.compLieHom T act
  letI := LieModule.compLieHom T act
  obtain ⟨v, hv, hc, hp⟩ := hτ'
  have hex : Q.ambientPair.inclusion e = (x : 𝔤) := by
    have hj : P.k.incl (j e) = Q.ambientPair.inclusion e :=
      DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) e
    exact hj.symm.trans (congrArg P.k.incl he)
  have hepos : (x : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement :=
    LieSubmodule.mem_iSup_of_mem γ.1.toLinear (LieSubmodule.mem_iSup_of_mem hγ x.property)
  have heroot : Q.ambientPair.inclusion e ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl := by
    rw [hex]
    exact ⟨x, hepos, rfl⟩
  have hprim : tri.HasPrimitiveVectorWith v ((ξ + C.noncompactShift) (D.coroot γ)) := by
    refine ⟨hv, ?_, ?_⟩
    · change act t v = (ξ + C.noncompactShift) (D.coroot γ) • v
      exact hc (D.coroot γ)
    · change act e v = 0
      exact hp e heroot
  obtain ⟨n, hn⟩ := hprim.exists_nat
  rw [hn, Complex.natCast_re]
  positivity

set_option maxHeartbeats 1700000 in
/-- The determinant shift of a compact Levi highest weight in the
prescribed Levi packet is dominant for the original ambient compact
root system. -/
theorem determinantShift_compactDominant_of_leviLambdaA
    (E : FiniteCoalgebraDecomposition B)
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hξ : C.IsLeviLambdaA ξ («λ» - Q.rhoU.comp C.includeCompact))
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ») :
    C.compactDominant (ξ + C.noncompactShift) := by
  classical
  let μ := ξ + C.noncompactShift
  have hpacket := (C.isLambdaA_of_leviLambdaA_of_weightShift ξ μ «λ» hξ rfl «hλ» hq).1
  refine ⟨C.isRealWeight_of_isLambdaA hpacket, ?_⟩
  let S := derivedSeries ℂ P.k 1
  let J := D.h.comap (S).incl
  letI : HasCentralRadical ℂ P.k := P.compact_hasCentralRadical
  letI : J.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
  letI : IsKilling ℂ S := isKilling_derivedSeries
  obtain ⟨H, e, he, hH⟩ :=
    PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  have hreg (α : J.root) : (α.1 H).re ≠ 0 := by
    obtain ⟨β, rfl⟩ := e.surjective α
    rw [hH]
    exact D.regular β
  let T : PositiveCartan S := ⟨J, H, hreg⟩
  let i := PositiveCartan.derivedCartanIncl D.h
  have hρ : D.rho.comp i = T.rho := by
    have hh := compactPositiveRootSum_restrict_derivedCartan H hreg e he hH
    change (compactPositiveRootSum D).comp i = (2 : ℂ) • T.rho at hh
    change ((1 / 2 : ℂ) • compactPositiveRootSum D).comp i = T.rho
    rw [LinearMap.smul_comp, hh, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hsimple (α : J.root) (hα : α ∈ T.rootBase.support) :
      0 ≤ ((μ.comp i) (T.rootSystem.coroot α)).re := by
    obtain ⟨γ, rfl⟩ := e.surjective α
    have hγ : 0 < (γ.1 D.positiveElement).re := by
      rw [← hH]
      exact (T.rootBase_isPos_iff _).mp (T.rootBase.isPos_of_mem_support hα)
    have hcor : D.coroot γ = i (T.rootSystem.coroot (e γ)) :=
      D.coroot_eq_derivedCoroot γ (e γ) (he γ)
    change 0 ≤ (μ (i (T.rootSystem.coroot (e γ)))).re
    rw [← hcor]
    by_cases hpos : 0 < (γ.1 C.compactGrading).re
    · have hρone := simple_coroot_complex_halfSum T.rootSystem T.rootBase (e γ) hα
      change ((1 / 2 : ℂ) • ∑ β ∈ Finset.univ.filter T.rootBase.IsPos,
        T.rootSystem.root β) (T.rootSystem.coroot (e γ)) = 1 at hρone
      have hρ' : D.rho (D.coroot γ) = 1 := by
        rw [hcor, ← LinearMap.comp_apply, hρ]
        unfold PositiveCartan.rho
        rw [show Finset.univ.filter (fun β : J.root ↦ 0 < (β.1 H).re) =
          Finset.univ.filter T.rootBase.IsPos from
            Finset.filter_congr (fun β _ ↦ (T.rootBase_isPos_iff β).symm)]
        exact hρone
      exact C.determinantShift_nonneg_at_outer_compactSimpleCoroot E τ ξ «λ» hτ hξ «hλ» hq γ hpos hρ'
    · have hre := le_antisymm (le_of_not_gt hpos) (C.compactRoot_grading_nonnegative γ hγ)
      obtain ⟨β, hβ⟩ := C.exists_full_root_restricting_to_compact γ
      have hh := LinearMap.congr_fun hβ C.compactGrading
      change (R).root β (C.includeCompact C.compactGrading) = γ.1 C.compactGrading at hh
      rw [C.grading_eq] at hh
      exact C.determinantShift_nonneg_at_levi_compactCoroot τ ξ hτ γ hγ
        (Complex.ext hre (by rw [← hh]; exact Q.grading_real β))
  intro γ hγ
  have hγ' : T.rootBase.IsPos (e γ) := (T.rootBase_isPos_iff _).mpr (by rw [hH]; exact hγ)
  rw [D.coroot_eq_derivedCoroot γ (e γ) (he γ)]
  exact pairing_nonneg_of_positive T.rootSystem T.rootBase (x := μ.comp i) hsimple hγ'

end ClassicalFPP.BottomLayerCartan
