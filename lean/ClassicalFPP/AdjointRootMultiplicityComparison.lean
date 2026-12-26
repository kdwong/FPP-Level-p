import ClassicalFPP.RestrictedPositiveRootMultiplicity
import ClassicalFPP.CompactDerivedCoroot
import ClassicalFPP.CompactWeylInversionNorm
import ClassicalFPP.DominantCharacter
import ClassicalFPP.WeylHalfSumInversions
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open Filter LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped TensorProduct Topology Classical

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- With the zero evaluation omitted, conjugate adjoint operators have the
same sum of any function of their root evaluations. The points are in the
same Cartan, and the nonzero root spaces are one-dimensional. -/
theorem sum_rootEvaluation_eq_of_adjoint_intertwiner
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (hdim : ∀ α : H.root, Module.finrank ℂ (rootSpace H (α.1 : H → ℂ)).toSubmodule = 1)
    (hscalar : ∀ (a : Module.Dual ℂ H) (x : L),
      x ∈ rootSpace H (a : H → ℂ) → ∀ T : H, ⁅(T : L), x⁆ = a T • x)
    {X Y : H} (U : (Module.End ℂ L)ˣ)
    (hU : LieAlgebra.ad ℂ L (Y : L) * (U : Module.End ℂ L) =
      (U : Module.End ℂ L) * LieAlgebra.ad ℂ L (X : L))
    (f : ℂ → ℝ) (hf : f 0 = 0) :
    (∑ α : H.root, f (α.1 X)) = ∑ α : H.root, f (α.1 Y) := by
  classical
  let F (a : H → ℂ) := (rootSpace H a).toSubmodule
  let W := ⨆ α : H.root, F α.1
  have hz : F 0 = H.toSubmodule := by
    change (rootSpace H 0).toSubmodule = _
    rw [rootSpace_zero_eq]
    rfl
  have hW : W = ⨆ a : H → ℂ, ⨆ (_ : a ≠ 0), F a := by
    apply le_antisymm
    · exact iSup_le fun α ↦ le_iSup_of_le (α.1 : H → ℂ)
        (le_iSup_of_le (H.isNonZero_coe_root α) le_rfl)
    · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
      by_cases hb : rootSpace H a = ⊥
      · simp [F, hb]
      · let χ : Weight ℂ H L := ⟨a, hb⟩
        have hχ : χ.IsNonZero := ha
        let α : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
        exact le_iSup (fun β : H.root ↦ F β.1) α
  have hcompl : IsCompl H.toSubmodule W := by
    constructor
    · rw [← hz, hW]
      have hI : iSupIndep F :=
        LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
      exact hI.disjoint_biSup (show ¬ (0 : H → ℂ) ≠ 0 from fun hn ↦ hn rfl)
    · apply codisjoint_iff.mpr
      apply top_unique
      have htop := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ H L)
      simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at htop
      rw [← htop]
      refine iSup_le fun a ↦ ?_
      by_cases ha : (a : H → ℂ) = 0
      · exact (show F a ≤ H.toSubmodule from by rw [ha, hz]).trans le_sup_left
      · exact (le_iSup (fun α : H.root ↦ F α.1)
          (⟨a, by simpa [LieSubalgebra.root, Weight.IsNonZero] using ha⟩ : H.root)).trans le_sup_right
  obtain ⟨bR, hbR⟩ := exists_basis_of_rootLines H (fun α : H.root ↦ α)
    Function.injective_id W rfl hdim
  let e := Submodule.prodEquivOfIsCompl H.toSubmodule W hcompl
  let b := ((Module.finBasis ℂ H).prod bR).map e
  let J := Fin (Module.finrank ℂ H) ⊕ H.root
  let eval (T : H) (j : J) : ℂ := Sum.elim (fun _ ↦ 0) (fun (α : H.root) ↦ α.1 T) j
  have hb (T : H) (j : J) : LieAlgebra.ad ℂ L (T : L) (b j) = eval T j • b j := by
    cases j with
    | inl k =>
      have he : b (Sum.inl k) = (Module.finBasis ℂ H k : L) := by
        simp [b, e, Module.Basis.prod_apply] <;>
          exact add_zero ((Module.finBasis ℂ H k : H) : L)
      rw [he, show eval T (Sum.inl k) = 0 from rfl, zero_smul]
      have hzero : (Module.finBasis ℂ H k : L) ∈ rootSpace H (0 : H → ℂ) := by
        change (Module.finBasis ℂ H k : L) ∈ F 0
        rw [hz]
        exact (Module.finBasis ℂ H k).property
      have ht := hscalar 0 (Module.finBasis ℂ H k : L) hzero T
      simpa using ht
    | inr α =>
      have he : b (Sum.inr α) = (bR α : L) := by
        simp [b, e, Module.Basis.prod_apply] <;> exact zero_add (bR α : L)
      rw [he]
      exact hscalar α.1.toLinear (bR α : L) (hbR α) T
  let A := LinearMap.GeneralLinearGroup.toLinearEquiv U
  let c := b.map A
  let d (_ : Unit) := LieAlgebra.ad ℂ L (Y : L)
  have hc (j : J) (t : Unit) : d t (c j) = eval X j • c j := by
    change LieAlgebra.ad ℂ L (Y : L) ((U : Module.End ℂ L) (b j)) =
      eval X j • (U : Module.End ℂ L) (b j)
    rw [← Module.End.mul_apply, hU, Module.End.mul_apply, hb, map_smul]
  obtain ⟨p, hp⟩ := exists_equiv_of_simultaneousEigenbases d c b
    (fun j _ ↦ eval X j) (fun j _ ↦ eval Y j) hc (fun j _ ↦ hb Y j)
  have hsum := Fintype.sum_equiv p (fun j ↦ f (eval X j)) (fun j ↦ f (eval Y j))
    (fun j ↦ congrArg f (congrFun (hp j).symm ()))
  simpa only [eval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hf,
    Finset.sum_const_zero, zero_add] using hsum

namespace BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "Φ" => Q.C.h.root

/-- An original compact root reflection preserves each of the two adjoint
root sums. The function applied to the evaluations vanishes at zero. -/
theorem compactReflection_preserves_adjointRootSums
    (α : D.h.root) (X : D.h) (f : ℂ → ℝ) (hf : f 0 = 0) :
    let Y := X - α.1 X • D.coroot α
    (∑ β : Φ, f (C.root β Y)) = (∑ β : Φ, f (C.root β X)) ∧
    (∑ β : D.h.root, f (β.1 Y)) = (∑ β : D.h.root, f (β.1 X)) := by
  let Y := X - α.1 X • D.coroot α
  let ρ := (LieAlgebra.ad ℂ 𝔤).comp (K).incl
  obtain ⟨U, hU⟩ := C.compactRoot_reflection_representation_intertwiner ρ α
  obtain ⟨V, hV⟩ := C.compactRoot_reflection_representation_intertwiner
    (LieAlgebra.ad ℂ K) α
  refine ⟨?_, ?_⟩
  · have hU' : LieAlgebra.ad ℂ 𝔤 (C.includeCompact Y : 𝔤) * (U : Module.End ℂ 𝔤) =
        (U : Module.End ℂ 𝔤) * LieAlgebra.ad ℂ 𝔤 (C.includeCompact X : 𝔤) := by
      rw [C.include_eq, C.include_eq]
      change ρ (Y : K) * (U : Module.End ℂ 𝔤) = (U : Module.End ℂ 𝔤) * ρ (X : K)
      exact hU X
    exact (sum_rootEvaluation_eq_of_adjoint_intertwiner Q.C.h
      (fun β ↦ IsKilling.finrank_rootSpace_eq_one β.1 (Q.C.h.isNonZero_coe_root β))
      (fun _ _ hx T ↦ IsKilling.lie_eq_smul_of_mem_rootSpace hx T) U hU' f hf).symm
  · exact (sum_rootEvaluation_eq_of_adjoint_intertwiner D.h finrank_compactRootSpace
      (fun a _ hx T ↦ C.compactRootSpace_lie_eq_smul a hx T) V (hV X) f hf).symm


private theorem sum_even_of_positiveHalf
    {J : Type*} [Fintype J] (p : J → Prop) [DecidablePred p]
    (e : J ≃ J) (he : ∀ j, p (e j) ↔ ¬ p j)
    (g : J → ℝ) (hg : ∀ j, g (e j) = g j) :
    (∑ j : J, g j) = 2 * ∑ j : {j : J // p j}, g j.val := by
  let a (j : J) := if p j then g j else 0
  let b (j : J) := if p j then 0 else g j
  have hs : (∑ j : J, g j) = (∑ j : J, a j) + ∑ j : J, b j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ by by_cases hj : p j <;> simp [a, b, hj])
  have hp : (∑ j : J, a j) = ∑ j : {j : J // p j}, g j.val := by
    dsimp only [a]
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) g (p := p)).symm
  have hm : (∑ j : J, b j) = ∑ j : J, a j := by
    rw [← Fintype.sum_equiv e (fun j ↦ b (e j)) b (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, he, hg, a]
    by_cases hj : p j <;> simp [hj]
  rw [hs, hm, hp, two_mul]

local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "j" => PositiveCartan.derivedCartanIncl D.h
local notation "R" => IsKilling.rootSystem (b)

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
local instance : IsKilling ℂ S := isKilling_derivedSeries

private theorem exists_compactRoot_negPerm :
    ∃ e : Equiv.Perm D.h.root, ∀ α H, (e α).1 H = -α.1 H := by
  obtain ⟨e, he⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical D.h
  let _ := (R).indexNeg
  let r : Equiv.Perm (b).root := Function.Involutive.toPerm (fun β ↦ -β) neg_neg
  let e' := e.trans (r.trans e.symm)
  refine ⟨e', fun α H ↦ ?_⟩
  obtain ⟨z, hz, y, hy, heq⟩ := exists_mem_center_add_mem_cartan_comap D.h (S)
    center_sup_derived_toSubmodule H
  let Z : D.h := ⟨z, center_le_of_isCartanSubalgebra D.h hz⟩
  let Y : b := ⟨y, hy⟩
  have hH : H = Z + j Y := Subtype.ext heq
  have hZ (β : D.h.root) : β.1 Z = 0 := root_apply_center_eq_zero D.h β Z hz
  have hn : e (e' α) = -(e α) := by simp [e', r]
  have hz' (β : D.h.root) : (β.1.toLinear : Module.Dual ℂ D.h) Z = 0 := hZ β
  change ((e' α).1.toLinear : Module.Dual ℂ D.h) H = -(α.1.toLinear : Module.Dual ℂ D.h) H
  rw [hH, map_add, map_add, hz', hz', zero_add, zero_add]
  change (e' α).1 (j Y) = -α.1 (j Y)
  have hleft : (R).root (e (e' α)) Y = (e' α).1 (j Y) := he (e' α) Y
  have hright : (R).root (e α) Y = α.1 (j Y) := he α Y
  exact hleft.symm.trans
    ((congrArg (fun β ↦ (R).root β Y) hn).trans
      ((congrArg (fun v : Module.Dual ℂ b ↦ v Y) ((R).root_eq_neg_iff.mpr rfl)).trans
        (congrArg Neg.neg hright)))

private theorem sum_fullAbsRoot_eq_twice_positive (H : D.h) :
    (∑ α : Φ, |(C.root α H).re|) =
      2 * ∑ α : {α : Φ // Q.C.rootBase.IsPos α}, |(C.root α.val H).re| := by
  classical
  let _ := Q.C.rootSystem.indexNeg
  let e : Equiv.Perm Φ := Function.Involutive.toPerm (fun α ↦ -α) neg_neg
  refine sum_even_of_positiveHalf Q.C.rootBase.IsPos e
    (RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase) (fun α ↦ |(C.root α H).re|) ?_
  intro α
  have hn : Q.C.rootSystem.root (-α) = -Q.C.rootSystem.root α :=
    Q.C.rootSystem.root_eq_neg_iff.mpr rfl
  change |(Q.C.rootSystem.root (-α) (C.includeCompact H)).re| =
    |(Q.C.rootSystem.root α (C.includeCompact H)).re|
  rw [hn, LinearMap.neg_apply, Complex.neg_re, abs_neg]

private theorem sum_compactAbsRoot_eq_twice_positive (H : D.h) :
    (∑ α : D.h.root, |(α.1 H).re|) =
      2 * ∑ α : {α : D.h.root // 0 < (α.1 D.positiveElement).re}, |(α.val.1 H).re| := by
  classical
  obtain ⟨e, he⟩ := exists_compactRoot_negPerm (D := D)
  apply sum_even_of_positiveHalf (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re) e
  · intro α
    rw [he, Complex.neg_re, neg_pos]
    constructor
    · exact fun h ↦ not_lt_of_ge h.le
    · exact fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (D.regular α)
  · intro α
    rw [he, Complex.neg_re, abs_neg]

/-- The absolute noncompact weight sum is unchanged by any original compact
root reflection. -/
theorem compactReflection_preserves_noncompactSupport {J : Type*} [Fintype J]
    (ν : J → C.Weight)
    (e : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ⊕ J ≃
      {α : Φ // Q.C.rootBase.IsPos α})
    (he : ∀ a, C.root (e a).val =
      Sum.elim (fun α : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ↦ α.1.1.toLinear) ν a)
    (α : D.h.root) (X : D.h) :
    (∑ i : J, |(ν i (X - α.1 X • D.coroot α)).re|) =
      ∑ i : J, |(ν i X).re| := by
  let Y := X - α.1 X • D.coroot α
  obtain ⟨hf, hk⟩ := C.compactReflection_preserves_adjointRootSums α X
    (fun z ↦ |z.re|) (by simp)
  change (∑ β : Φ, |(C.root β Y).re|) = (∑ β : Φ, |(C.root β X).re|) at hf
  change (∑ β : D.h.root, |(β.1 Y).re|) = (∑ β : D.h.root, |(β.1 X).re|) at hk
  rw [C.sum_fullAbsRoot_eq_twice_positive Y, C.sum_fullAbsRoot_eq_twice_positive X] at hf
  rw [sum_compactAbsRoot_eq_twice_positive (D := D) Y,
    sum_compactAbsRoot_eq_twice_positive (D := D) X] at hk
  change 2 * (∑ β : {β : D.h.root // 0 < (β.1 D.positiveElement).re},
      |((β.1.1.toLinear : C.Weight) Y).re|) =
    2 * (∑ β : {β : D.h.root // 0 < (β.1 D.positiveElement).re},
      |((β.1.1.toLinear : C.Weight) X).re|) at hk
  rw [C.sum_noncompactPositiveWeight_eq_full_sub_compact ν e he (fun x ↦ |(x Y).re|),
    C.sum_noncompactPositiveWeight_eq_full_sub_compact ν e he (fun x ↦ |(x X).re|)]
  linarith only [hf, hk]


private theorem weight_eq_of_derived_and_center
    (v u : C.Weight) (h : v.comp j = u.comp j)
    (hc : ∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) : v = u := by
  ext X
  obtain ⟨z, hz, y, hy, he⟩ := exists_mem_center_add_mem_cartan_comap D.h (S)
    center_sup_derived_toSubmodule X
  let Z : D.h := ⟨z, center_le_of_isCartanSubalgebra D.h hz⟩
  let Y : b := ⟨y, hy⟩
  have hX : X = Z + j Y := Subtype.ext he
  rw [hX, map_add, map_add, hc Z hz]
  exact congrArg (u Z + ·) (LinearMap.congr_fun h Y)

set_option maxHeartbeats 1300000 in
private theorem exists_rootReflection_lift (β : (b).root) :
    ∃ α : D.h.root, ∀ u : C.Weight,
      (u - u (D.coroot α) • α.1.toLinear).comp j =
        (RootPairing.Equiv.reflection (R) β) • (u.comp j) := by
  obtain ⟨e, he⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical D.h
  obtain ⟨α, hα⟩ := e.surjective β
  have hroot (H : b) : β.1 H = α.1 (j H) := hα ▸ he α H
  have hcoroot := D.coroot_eq_derivedCoroot α β hroot
  refine ⟨α, fun u ↦ ?_⟩
  rw [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply]
  simp only [LinearMap.sub_comp, LinearMap.smul_comp]
  have hres : α.1.toLinear.comp j = (R).root β := LinearMap.ext fun H ↦ (hroot H).symm
  rw [hres, hcoroot]
  rfl

set_option maxHeartbeats 1300000 in
private theorem exists_realWeight_of_derivedWeyl
    (u : C.Weight) (hu : C.IsRealWeight u) (w : (R).weylGroup) :
    ∃ v : C.Weight, C.IsRealWeight v ∧ v.comp j = w • (u.comp j) ∧
      (∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) ∧
      D.weightForm v v = D.weightForm u u := by
  obtain ⟨w, hw⟩ := w
  change ∃ v : C.Weight, C.IsRealWeight v ∧ v.comp j = w • (u.comp j) ∧
    (∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) ∧ D.weightForm v v = D.weightForm u u
  revert u
  induction hw using RootPairing.weylGroup.induction with
  | one =>
    intro u hu
    exact ⟨u, hu, (one_smul _ _).symm, fun _ _ ↦ rfl, rfl⟩
  | mem β =>
    intro u hu
    obtain ⟨α, hα⟩ := C.exists_rootReflection_lift β
    let v := u - u (D.coroot α) • α.1.toLinear
    have hc : u (D.coroot α) = ((u (D.coroot α)).re : ℂ) :=
      Complex.ext rfl (by simp [C.realWeight_compactCoroot_real u hu α])
    have hv : C.IsRealWeight v := by
      unfold v
      rw [hc]
      exact C.realWeightSpace.sub_mem hu
        (C.realWeightSpace.smul_mem (u (D.coroot α)).re (C.compactRoot_real_on_imaginary α))
    refine ⟨v, hv, hα u, fun H hH ↦ ?_, D.reflection_invariant α u u⟩
    change u H - u (D.coroot α) • α.1 H = u H
    rw [root_apply_center_eq_zero D.h α H hH, smul_zero, sub_zero]
  | mul a₁ a₂ ha₁ ha₂ iha ihb =>
    intro u hu
    obtain ⟨v, hv, hvc, hvz, hvn⟩ := ihb u hu
    obtain ⟨t, ht, htc, htz, htn⟩ := iha v hv
    refine ⟨t, ht, ?_, fun H hH ↦ (htz H hH).trans (hvz H hH), htn.trans hvn⟩
    exact htc.trans ((congrArg (fun η : Module.Dual ℂ b ↦ a₁ • η) hvc).trans (mul_smul _ _ _).symm)

set_option maxHeartbeats 1300000 in
/-- A derived compact Weyl element acts contragrediently on a direction
in the original compact Cartan. This action preserves any quantity
invariant under the original normalized compact root reflections. -/
theorem exists_derivedWeylDirection_with_invariant
    {E : Type*} (F : D.h → E)
    (hF : ∀ (α : D.h.root) H, F (H - α.1 H • D.coroot α) = F H)
    (w : (R).weylGroup) (X : D.h) :
    ∃ Y : D.h, F Y = F X ∧
      ∀ (v u : C.Weight), v.comp j = w • (u.comp j) →
        (∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) → v Y = u X := by
  obtain ⟨w, hw⟩ := w
  change ∃ Y : D.h, F Y = F X ∧
    ∀ (v u : C.Weight), v.comp j = w • (u.comp j) →
      (∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) → v Y = u X
  revert X
  induction hw using RootPairing.weylGroup.induction with
  | one =>
    intro X
    exact ⟨X, rfl, fun v u h hc ↦
      LinearMap.congr_fun (C.weight_eq_of_derived_and_center v u (by simpa using h) hc) X⟩
  | mem β =>
    intro X
    obtain ⟨α, hα⟩ := C.exists_rootReflection_lift β
    refine ⟨X - α.1 X • D.coroot α, hF α X, fun v u h hc ↦ ?_⟩
    let u' := u - u (D.coroot α) • α.1.toLinear
    have hu' : u'.comp j = (RootPairing.Equiv.reflection (R) β) • (u.comp j) := hα u
    have hcenter (H : D.h) (hH : (H : K) ∈ center ℂ K) : v H = u' H := by
      change v H = u H - u (D.coroot α) • α.1 H
      rw [root_apply_center_eq_zero D.h α H hH, smul_zero, sub_zero]
      exact hc H hH
    rw [C.weight_eq_of_derived_and_center v u' (h.trans hu'.symm) hcenter]
    simp only [u', LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul,
      Weight.toLinear_apply, D.coroot_normalized]
    ring
  | mul u v hu hv ihu ihv =>
    intro X
    obtain ⟨Y, hY, hYpair⟩ := ihv X
    obtain ⟨Z, hZ, hZpair⟩ := ihu Y
    refine ⟨Z, hZ.trans hY, fun a c h hc ↦ ?_⟩
    obtain ⟨d, hd, hdc, _⟩ := D.exists_weight_of_derivedWeyl c ⟨v, hv⟩
    have hd' : d.comp j = v • (c.comp j) := hd
    have ha' : a.comp j = u • (d.comp j) := by rw [hd', ← mul_smul]; exact h
    have had (H : D.h) (hH : (H : K) ∈ center ℂ K) : a H = d H :=
      (hc H hH).trans (hdc H hH).symm
    exact (hZpair a d ha' had).trans (hYpair d c hd' hdc)


set_option maxHeartbeats 1400000 in
/-- The Weyl transport arising from a compact Levi highest weight sends the
original grading to a direction nonnegative on the positive compact Levi
roots. -/
theorem compactLeviPositive_nonneg_on_gradingWeylDirection
    (γ κ : C.Weight) (w : (R).weylGroup) (Y : D.h)
    (hw : (κ + D.rho).comp j = w • ((γ + D.rho).comp j))
    (hdir : ∀ (v u : C.Weight), v.comp j = w • (u.comp j) →
      (∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) →
      v Y = u C.compactGrading)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hκ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (κ (D.coroot α)).re)
    (α : D.h.root) (hα : 0 < (α.1 D.positiveElement).re)
    (hα₀ : α.1 C.compactGrading = 0) :
    0 ≤ (α.1 Y).re := by
  classical
  obtain ⟨Hₛ, e, he, heH⟩ := PositiveCartan.exists_derivedElement_rootComparison
    D.h D.positiveElement
  let Dₛ : PositiveCartan S := ⟨(b), Hₛ, fun β ↦ by
    obtain ⟨a, rfl⟩ := e.surjective β
    rw [heH]
    exact D.regular a⟩
  let base := Dₛ.rootBase
  have hpos (a : D.h.root) : base.IsPos (e a) ↔ 0 < (a.1 D.positiveElement).re := by
    change Dₛ.rootBase.IsPos (e a) ↔ _
    rw [Dₛ.rootBase_isPos_iff, show Dₛ.positiveElement = Hₛ from rfl, heH]
  have hroot (a : D.h.root) : a.1.toLinear.comp j = (R).root (e a) :=
    LinearMap.ext fun x ↦ (he a x).symm
  have hcor (a : D.h.root) : D.coroot a = j ((R).coroot (e a)) :=
    D.coroot_eq_derivedCoroot a (e a) (he a)
  have hρ : D.rho.comp j = (1 / 2 : ℂ) • ∑ β ∈ Finset.univ.filter base.IsPos, (R).root β := by
    ext x
    unfold CompactWeightData.rho
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_filter]
    congr 1
    apply Fintype.sum_equiv e
    intro a
    by_cases ha : base.IsPos (e a)
    · rw [if_pos ((hpos a).mp ha), if_pos ha]
      exact LinearMap.congr_fun (hroot a) x
    · rw [if_neg (fun h ↦ ha ((hpos a).mpr h)), if_neg ha] <;> simp only [LinearMap.zero_apply]
  have hρpos (a : D.h.root) (ha : 0 < (a.1 D.positiveElement).re) :
      0 < (D.rho (D.coroot a)).re := by
    rw [hcor]
    change 0 < ((R).coroot' (e a) (D.rho.comp j)).re
    rw [hρ]
    exact pairing_positive_halfSum (R) base (e a) ((hpos a).mpr ha)
  let β := ((R).weylGroupToPerm w).symm (e α)
  have hpβ : base.IsPos β := by
    by_contra hneg
    have hγstrict (a : (b).root) (ha : base.IsPos a) :
        0 < ((R).coroot' a ((γ + D.rho).comp j)).re := by
      obtain ⟨c, rfl⟩ := e.surjective a
      change 0 < ((γ + D.rho) (j ((R).coroot (e c)))).re
      rw [← hcor, LinearMap.add_apply, Complex.add_re]
      exact add_pos_of_nonneg_of_pos (hγ c ((hpos c).mp ha)) (hρpos c ((hpos c).mp ha))
    have hn := pairing_neg_of_weyl_inverse_negative (R) base w _ hγstrict (e α) hneg
    change ((R).coroot' (e α) (w • ((γ + D.rho).comp j))).re < 0 at hn
    rw [← hw] at hn
    change ((κ + D.rho) (j ((R).coroot (e α)))).re < 0 at hn
    rw [← hcor, LinearMap.add_apply, Complex.add_re] at hn
    exact (add_pos_of_nonneg_of_pos (hκ α hα hα₀) (hρpos α hα)).not_gt hn
  let α' := e.symm β
  have ha' : 0 < (α'.1 D.positiveElement).re := (hpos α').mp (by
    simpa only [α', Equiv.apply_symm_apply] using hpβ)
  have hw' : α.1.toLinear.comp j = w • (α'.1.toLinear.comp j) := by
    have hβ : (R).weylGroupToPerm w (e α') = e α := by
      exact (congrArg ((R).weylGroupToPerm w) (e.apply_symm_apply β)).trans
        (((R).weylGroupToPerm w).apply_symm_apply (e α))
    calc
      _ = (R).root (e α) := hroot α
      _ = (R).root ((R).weylGroupToPerm w (e α')) := congrArg (R).root hβ.symm
      _ = w • (R).root (e α') := ((R).weylGroup_apply_root w (e α')).symm
      _ = _ := congrArg (fun η : Module.Dual ℂ b ↦ w • η) (hroot α').symm
  have heq := hdir α.1.toLinear α'.1.toLinear hw' (fun H hH ↦ by
    change α.1 H = α'.1 H
    rw [root_apply_center_eq_zero D.h α H hH, root_apply_center_eq_zero D.h α' H hH])
  change α.1 Y = α'.1 C.compactGrading at heq
  rw [heq]
  exact C.compactRoot_grading_nonnegative α' ha'


private theorem compactCoroot_nonnegative_of_fullDominant
    («λ» : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ»)
    (α : D.h.root) (hα : 0 < (α.1 D.positiveElement).re) :
    0 ≤ («λ» (D.coroot α)).re := by
  obtain ⟨β, hβ⟩ := C.exists_full_root_restricting_to_compact α
  have hβp : Q.C.rootBase.IsPos β := by
    apply (C.positive_full β (C.root_restrict_ne_zero β)).mpr
    rw [show β.1 (C.includeCompact C.positiveElement) = α.1 C.positiveElement from
      LinearMap.congr_fun hβ _]
    exact (C.positive_compact α).mpr hα
  have hp := «hλ».2 β trivial hβp
  rw [hβ] at hp
  have he := C.compact_weightForm_root_eq_coroot «λ» α (C.realWeight_compactCoroot_real «λ» «hλ».1 α)
  have hn : 0 < D.weightForm α.1.toLinear α.1.toLinear :=
    D.positive _ (fun h ↦ D.h.isNonZero_coe_root α (funext fun H ↦ by
      change α.1 H = 0
      simpa only [LieModule.Weight.toLinear_apply, LinearMap.zero_apply] using LinearMap.congr_fun h H))
  exact nonneg_of_mul_nonneg_left (he ▸ mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp) hn

set_option maxHeartbeats 1700000 in
/-- Evaluating at the grading element is maximized by the dominant compact
representative of a derived Weyl orbit with the same central restriction. -/
theorem re_grading_le_of_derivedWeyl_of_dominant
    («λ» v : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ»)
    (w : (R).weylGroup) (hw : v.comp j = w • («λ».comp j))
    (hc : ∀ H : D.h, (H : K) ∈ center ℂ K → v H = «λ» H) :
    (v C.compactGrading).re ≤ («λ» C.compactGrading).re := by
  obtain ⟨A, e, he, heA⟩ := PositiveCartan.exists_derivedElement_rootComparison
    D.h D.positiveElement
  let Dₛ : PositiveCartan S := ⟨(b), A, fun β ↦ by
    obtain ⟨a, rfl⟩ := e.surjective β
    rw [heA]
    exact D.regular a⟩
  let base := Dₛ.rootBase
  obtain ⟨z, hz, y, hy, heY⟩ := exists_mem_center_add_mem_cartan_comap D.h (S)
    center_sup_derived_toSubmodule C.compactGrading
  let Z : D.h := ⟨z, center_le_of_isCartanSubalgebra D.h hz⟩
  let Y : b := ⟨y, hy⟩
  have hY : C.compactGrading = Z + j Y := Subtype.ext heY
  have hpos (α : D.h.root) : base.IsPos (e α) ↔ 0 < (α.1 D.positiveElement).re := by
    change Dₛ.rootBase.IsPos (e α) ↔ _
    rw [Dₛ.rootBase_isPos_iff, show Dₛ.positiveElement = A from rfl, heA]
  have hgrade (α : D.h.root) : (e α).1 Y = α.1 C.compactGrading := by
    rw [he α, hY]
    change (α.1.toLinear : C.Weight) (j Y) = (α.1.toLinear : C.Weight) (Z + j Y)
    have hz' : (α.1.toLinear : C.Weight) Z = 0 := root_apply_center_eq_zero D.h α Z hz
    rw [map_add, hz', zero_add]
  have hcor (α : D.h.root) :
      (R).coroot' (e α) («λ».comp j) = «λ» (D.coroot α) := by
    change «λ» (j ((R).coroot (e α))) = «λ» (D.coroot α)
    exact congrArg «λ» (D.coroot_eq_derivedCoroot α (e α) (he α)).symm
  have hYq (i : (b).root) (hi : i ∈ base.support) :
      0 ≤ (((R).root i) Y).re := by
    obtain ⟨α, rfl⟩ := e.surjective i
    change 0 ≤ ((e α).1 Y).re
    rw [hgrade]
    exact C.compactRoot_grading_nonnegative α ((hpos α).mp (base.isPos_of_mem_support hi))
  have hAr (i : (b).root) (hi : i ∈ base.support) :
      0 < (((R).root i) A).re := (Dₛ.rootBase_isPos_iff i).mp (base.isPos_of_mem_support hi)
  have «hλd» (i : (b).root) (hi : i ∈ base.support) :
      0 ≤ ((R).coroot' i («λ».comp j)).re := by
    obtain ⟨α, rfl⟩ := e.surjective i
    rw [hcor]
    exact C.compactCoroot_nonnegative_of_fullDominant «λ» «hλ» α
      ((hpos α).mp (base.isPos_of_mem_support hi))
  have «hλr» (i : (b).root) : ((R).coroot' i («λ».comp j)).im = 0 := by
    obtain ⟨α, rfl⟩ := e.surjective i
    rw [hcor]
    exact C.realWeight_compactCoroot_real «λ» «hλ».1 α
  have hle := evaluation_re_weyl_le_of_dominant (R) base («λ».comp j)
    (LinearMap.applyₗ Y) (LinearMap.applyₗ A) hYq hAr «hλd» «hλr» w
  change ((w • («λ».comp j)) Y).re ≤ («λ» (j Y)).re at hle
  rw [← hw] at hle
  change (v (j Y)).re ≤ («λ» (j Y)).re at hle
  rw [hY, map_add, map_add, hc Z hz, Complex.add_re, Complex.add_re]
  exact add_le_add le_rfl hle



private theorem exists_positive_grading_perturbation
    («λ» a : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ»)
    (hq : C.ContainsLambdaAParabolic «λ») (ha : C.IsRealWeight a)
    (haPair : ∀ v : C.Weight, C.IsRealWeight v →
      D.weightForm v a = (v C.compactGrading).re) :
    ∃ t : ℝ, 0 < t ∧ C.Dominant (fun _ ↦ True) («λ» - t • a) := by
  let B₀ := D.weightForm
  let A := {α : Φ // Q.C.rootBase.IsPos α ∧ 0 < B₀ «λ» (C.root α)}
  have hpair (t : ℝ) (α : Φ) :
      B₀ («λ» - t • a) (C.root α) = B₀ «λ» (C.root α) - t * B₀ a (C.root α) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ α : A, 0 < B₀ («λ» - t • a) (C.root α.val) := by
    apply eventually_all.mpr
    intro α
    have hf : Continuous (fun t : ℝ ↦ B₀ «λ» (C.root α.val) - t * B₀ a (C.root α.val)) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    have h₀ : (B₀ «λ» (C.root α.val) - (0 : ℝ) * B₀ a (C.root α.val)) ∈ Set.Ioi 0 := by
      simpa using α.property.2
    have ht := Filter.Tendsto.eventually hf.continuousAt (Ioi_mem_nhds h₀)
    exact (ht.filter_mono nhdsWithin_le_nhds).mono (fun t ht ↦ by
      rw [hpair]
      exact ht)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hw⟩ := (hsmall.and hpos).exists
  refine ⟨t, ht, C.realWeightSpace.sub_mem «hλ».1 (C.realWeightSpace.smul_mem t ha),
    fun α _ hα ↦ ?_⟩
  by_cases hzero : B₀ «λ» (C.root α) = 0
  · have hg := C.activeRoot_grading_eq_zero «λ» hq α hzero
    have ha₀ : B₀ a (C.root α) = 0 := by
      rw [D.symmetric.eq, haPair _ (C.isRealWeight_root α)]
      simpa only [BottomLayerCartan.root, LinearMap.comp_apply, C.grading_eq,
        LieAlgebra.IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply, hg, Complex.zero_re]
    rw [hpair, hzero, ha₀, mul_zero, sub_zero]
  · exact (hw ⟨α, hα, lt_of_le_of_ne («hλ».2 α trivial hα) (Ne.symm hzero)⟩).le

set_option maxHeartbeats 1300000 in
/-- Equality at the projected parameter forces the transported grading
functional to agree with the original grading on all real weights. -/
private theorem gradingEvaluation_eq_of_projectedWeyl_equality
    («λ» : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (w : (R).weylGroup) (Y : D.h)
    (hdir : ∀ (v u : C.Weight), v.comp j = w • (u.comp j) →
      (∀ H : D.h, (H : K) ∈ center ℂ K → v H = u H) → v Y = u C.compactGrading)
    (he : («λ» Y).re = («λ» C.compactGrading).re) :
    ∀ v : C.Weight, C.IsRealWeight v → (v Y).re = (v C.compactGrading).re := by
  let X := C.compactGrading
  let L (H : D.h) : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ H).restrictScalars ℝ)
  obtain ⟨a, ha, hA⟩ := C.exists_realWeight_representing (L X)
  obtain ⟨b₀, hb, hB⟩ := C.exists_realWeight_representing (L Y)
  have hA' (v : C.Weight) (hv : C.IsRealWeight v) : D.weightForm v a = (v X).re := hA v hv
  have hB' (v : C.Weight) (hv : C.IsRealWeight v) : D.weightForm v b₀ = (v Y).re := hB v hv
  obtain ⟨t, ht, hdom⟩ := C.exists_positive_grading_perturbation «λ» a «hλ» hq ha hA'
  let δ := «λ» - t • a
  obtain ⟨δ', hδ', hδz, _⟩ := D.exists_weight_of_derivedWeyl δ w⁻¹
  have hδlift : δ.comp j = w • (δ'.comp j) := by
    let v : Module.Dual ℂ b := δ.comp j
    have h : δ'.comp j = w⁻¹ • v := hδ'
    exact (smul_inv_smul w v).symm.trans (congrArg (fun η : Module.Dual ℂ b ↦ w • η) h.symm)
  have hδY : (δ Y).re ≤ (δ X).re := by
    rw [hdir δ δ' hδlift (fun H hH ↦ (hδz H hH).symm)]
    exact C.re_grading_le_of_derivedWeyl_of_dominant δ δ' hdom w⁻¹ hδ' hδz
  have hle : (a X).re ≤ (a Y).re := by
    change ((«λ» - (t : ℂ) • a) Y).re ≤ ((«λ» - (t : ℂ) • a) X).re at hδY
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he, X] at hδY
    exact le_of_mul_le_mul_left (by linarith only [hδY]) ht
  obtain ⟨c, hc, hcb, hcz, hnorm⟩ := C.exists_realWeight_of_derivedWeyl b₀ hb w⁻¹
  have hblift : b₀.comp j = w • (c.comp j) := by
    let v : Module.Dual ℂ b := b₀.comp j
    have h : c.comp j = w⁻¹ • v := hcb
    exact (smul_inv_smul w v).symm.trans (congrArg (fun η : Module.Dual ℂ b ↦ w • η) h.symm)
  have hbc : D.weightForm b₀ b₀ = D.weightForm c a := by
    rw [hB' b₀ hb, hA' c hc, hdir b₀ c hblift (fun H hH ↦ (hcz H hH).symm)]
  have hdist : 0 ≤ D.weightForm (c - a) (c - a) := by
    by_cases hzero : c - a = 0
    · simp [hzero]
    · exact (D.positive _ hzero).le
  have hnormle : D.weightForm b₀ b₀ ≤ D.weightForm a a := by
    simp only [map_sub, LinearMap.sub_apply, D.symmetric.eq a c, ← hbc, hnorm] at hdist
    linarith only [hdist]
  have hba : b₀ = a := by
    by_contra hn
    have hd := D.positive (b₀ - a) (sub_ne_zero.mpr hn)
    have hinner : D.weightForm a a ≤ D.weightForm a b₀ := by
      rw [hA' a ha, hB' a ha]
      exact hle
    simp only [map_sub, LinearMap.sub_apply, D.symmetric.eq b₀ a] at hd
    linarith only [hd, hnormle, hinner]
  intro v hv
  rw [← hB' v hv, hba, hA' v hv]

private theorem half_sum_noncompactPositive_at_grading
    {J : Type*} [Fintype J] (ν : J → C.Weight)
    (e : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ⊕ J ≃
      {α : Φ // Q.C.rootBase.IsPos α})
    (he : ∀ a, C.root (e a).val =
      Sum.elim (fun α : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ↦ α.1.1.toLinear) ν a) :
    (1 / 2 : ℝ) * (∑ z : J, (ν z C.compactGrading).re) =
      ((C.rho (fun _ ↦ True) - D.rho) C.compactGrading).re := by
  classical
  rw [C.sum_noncompactPositiveWeight_eq_full_sub_compact ν e he
    (fun a ↦ (a C.compactGrading).re)]
  unfold BottomLayerCartan.rho CompactWeightData.rho
  simp only [true_and, LinearMap.sub_apply, Complex.sub_re, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.sum_apply]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero,
    Complex.re_sum, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  ring

set_option maxHeartbeats 1800000 in
/-- The exterior-weight support estimate evaluated on a direction with
invariant noncompact support. -/
private theorem exteriorWeight_support_grading_bound
    {J : Type*} [Fintype J] [DecidableEq J] (ν : J → C.Weight)
    (e : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ⊕ J ≃
      {α : Φ // Q.C.rootBase.IsPos α})
    (he : ∀ a, C.root (e a).val =
      Sum.elim (fun α : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ↦ α.1.1.toLinear) ν a)
    (s : Finset J) (hs : ∀ a ∈ s, 0 < (ν a C.compactGrading).re)
    (μ «λ» κ : C.Weight) («hλ» : C.IsLambdaA μ «λ»)
    (hq : C.ContainsLambdaAParabolic «λ») (hκμ : κ = μ - ∑ a ∈ s, ν a)
    (Y : D.h)
    (hY : ∀ a : {α : D.h.root // 0 < (α.1 D.positiveElement).re},
      D.weightForm «λ» a.1.1.toLinear = 0 → 0 ≤ (a.1.1 Y).re)
    (hF : (∑ a : J, |(ν a Y).re|) = ∑ a : J, |(ν a C.compactGrading).re|) :
    C.IsRealWeight κ ∧
      ((κ + D.rho - «λ») Y).re ≤
        ((C.rho (fun _ ↦ True) - D.rho) C.compactGrading).re := by
  classical
  let L (H : D.h) : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ H).restrictScalars ℝ)
  obtain ⟨y, hy, hyPair⟩ := C.exists_realWeight_representing (L Y)
  have hν (a : J) : C.IsRealWeight (ν a) := by
    have ha : C.root (e (Sum.inr a)).val = ν a := he (Sum.inr a)
    exact ha ▸ C.isRealWeight_root (e (Sum.inr a)).val
  have hyc (a : {a : D.h.root // 0 < (a.1 D.positiveElement).re})
      (ha : D.weightForm «λ» a.1.1.toLinear = 0) :
      0 ≤ D.weightForm a.1.1.toLinear y := by
    rw [hyPair _ (C.compactRoot_real_on_imaginary a.val)]
    exact hY a ha
  have hS (a : J) (ha : a ∈ s) : D.weightForm «λ» (ν a) ≠ 0 :=
    (C.weightForm_lambdaA_pos_of_matched_noncompactPositive_grade ν e he «λ» «hλ».2.1
      hq a (hs a ha)).ne'
  have hbound := C.weightForm_exteriorWeight_sub_projection_le_noncompactSupport
    ν e he μ «λ» y «hλ» hy hyc s hS
  have hrewrite : μ + D.rho - (∑ a ∈ s, ν a) - «λ» = κ + D.rho - «λ» := by
    rw [hκμ]
    abel
  rw [hrewrite] at hbound
  have hκreal : C.IsRealWeight κ := by
    change κ ∈ C.realWeightSpace
    rw [hκμ]
    exact C.realWeightSpace.sub_mem (C.isRealWeight_of_isLambdaA «hλ»)
      (Submodule.sum_mem _ fun a _ ↦ hν a)
  have hreal : C.IsRealWeight (κ + D.rho - «λ») :=
    C.realWeightSpace.sub_mem (C.realWeightSpace.add_mem hκreal C.isRealWeight_compactRho) «hλ».2.1.1
  rw [hyPair _ hreal] at hbound
  simp_rw [hyPair _ (hν _)] at hbound
  change ((κ + D.rho - «λ») Y).re ≤ (1 / 2 : ℝ) * ∑ a : J, |(ν a Y).re| at hbound
  rw [hF, C.sum_abs_noncompactPositiveWeight_at_grading ν e he,
    C.half_sum_noncompactPositive_at_grading ν e he] at hbound
  exact ⟨hκreal, hbound⟩

set_option maxHeartbeats 1800000 in
/-- A compact highest weight whose shifted Weyl orbit contains a Levi
highest weight obtained by omitting positive noncompact radical factors
has real grading at most that of the prescribed ambient weight. Equality
forces the original chamber weight and the full transverse determinant. -/
theorem exteriorWeightWeylOrbit_re_grading_le_and_eq
    {J : Type*} [Fintype J] [DecidableEq J] (ν : J → C.Weight)
    (e : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ⊕ J ≃
      {α : Φ // Q.C.rootBase.IsPos α})
    (he : ∀ a, C.root (e a).val =
      Sum.elim (fun α : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ↦ α.1.1.toLinear) ν a)
    (s : Finset J) (hs : ∀ a ∈ s, 0 < (ν a C.compactGrading).re)
    (μ «λ» γ κ : C.Weight) («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (hκμ : κ = μ - ∑ a ∈ s, ν a)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hκ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (κ (D.coroot α)).re)
    (w : (R).weylGroup) (hw : (κ + D.rho).comp j = w • ((γ + D.rho).comp j))
    (hz : ∀ H : D.h, (H : K) ∈ center ℂ K → κ H = γ H) :
    (γ C.compactGrading).re ≤ (μ C.compactGrading).re ∧
      ((μ C.compactGrading).re ≤ (γ C.compactGrading).re → s = ∅ ∧ κ = μ) := by
  trace "exterior Weyl grading: entered proof"
  classical
  let X := C.compactGrading
  let F (H : D.h) := ∑ a : J, |(ν a H).re|
  obtain ⟨Y, hF, hdir⟩ := C.exists_derivedWeylDirection_with_invariant F
    (C.compactReflection_preserves_noncompactSupport ν e he) w X
  trace "exterior Weyl grading: invariant direction"
  have hshifted := hdir (κ + D.rho) (γ + D.rho) hw (fun H hH ↦ by
    simp only [LinearMap.add_apply, hz H hH])
  trace "exterior Weyl grading: shifted direction"
  obtain ⟨«λ'», «hλ'», «hλ'z», _⟩ := D.exists_weight_of_derivedWeyl «λ» w⁻¹
  trace "exterior Weyl grading: projected-weight orbit"
  have «hλ''» : «λ».comp j = w • («λ'».comp j) := by
    change «λ'».comp j = w⁻¹ • («λ».comp j) at «hλ'»
    exact ((congrArg (fun η : Module.Dual ℂ (b) ↦ w • η) «hλ'»).trans
      (smul_inv_smul w («λ».comp j))).symm
  have «hλY» : («λ» Y).re ≤ («λ» X).re := by
    have hvalue : («λ» Y).re = («λ'» X).re :=
      congrArg Complex.re (hdir «λ» «λ'» «hλ''» (fun H hH ↦ («hλ'z» H hH).symm))
    have hdominant : («λ'» X).re ≤ («λ» X).re :=
      C.re_grading_le_of_derivedWeyl_of_dominant «λ» «λ'» «hλ».2.1 w⁻¹ «hλ'» «hλ'z»
    exact hvalue.le.trans hdominant
  trace "exterior Weyl grading: projected-weight bound"
  have hYpos (a : {a : D.h.root // 0 < (a.1 D.positiveElement).re})
      (ha : D.weightForm «λ» a.1.1.toLinear = 0) : 0 ≤ (a.1.1 Y).re := by
    have hroot : C.root (e (Sum.inl a)).val = a.1.1.toLinear := he (Sum.inl a)
    have hpairZero : D.weightForm «λ» (C.root (e (Sum.inl a)).val) = 0 :=
      (congrArg (fun η : C.Weight ↦ D.weightForm «λ» η) hroot).trans ha
    have hε := C.activeRoot_grading_eq_zero «λ» hq (e (Sum.inl a)).val hpairZero
    have hzero : a.1.1 X = 0 := by
      have hCzero : C.root (e (Sum.inl a)).val X = 0 := by
        simpa only [X, BottomLayerCartan.root, LinearMap.comp_apply, C.grading_eq,
          PositiveCartan.rootSystem, IsKilling.rootSystem_root_apply,
          LieModule.Weight.toLinear_apply] using hε
      exact (LinearMap.congr_fun hroot X).symm.trans hCzero
    exact C.compactLeviPositive_nonneg_on_gradingWeylDirection γ κ w Y hw hdir
      hγ hκ a.val a.property hzero
  trace "exterior Weyl grading: zero-root direction"
  obtain ⟨hκreal, hbound⟩ := C.exteriorWeight_support_grading_bound
    ν e he s hs μ «λ» κ «hλ» hq hκμ Y hYpos (by simpa only [F, X] using hF)
  trace "exterior Weyl grading: support bound"
  let L (H : D.h) : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ H).restrictScalars ℝ)
  have hproj := C.functional_eq_of_chamberProjection
    (μ + 2 • D.rho - C.rho (fun _ ↦ True)) «λ»
    (C.realWeightSpace.sub_mem «hλ».1.1 C.isRealWeight_chamberRho) «hλ».2 hq
    (L X) (fun α hh ↦ by
      change (C.root α X).re = 0
      simpa only [X, BottomLayerCartan.root, LinearMap.comp_apply, C.grading_eq,
        PositiveCartan.rootSystem, IsKilling.rootSystem_root_apply,
        LieModule.Weight.toLinear_apply] using hh)
  trace "exterior Weyl grading: chamber projection"
  change ((μ + 2 • D.rho - C.rho (fun _ ↦ True)) X).re = («λ» X).re at hproj
  rw [LinearMap.sub_apply, hshifted, Complex.sub_re] at hbound
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Complex.sub_re, Complex.add_re,
    two_nsmul, X] at hproj hbound «hλY»
  refine ⟨by linarith only [hbound, hproj, «hλY»], fun hreverse ↦ ?_⟩
  have «hλeq» : («λ» Y).re = («λ» C.compactGrading).re := by
    apply le_antisymm «hλY»
    linarith only [hbound, hproj, hreverse]
  have hsame := C.gradingEvaluation_eq_of_projectedWeyl_equality «λ» «hλ».2.1 hq w Y hdir «hλeq»
  have hκγ : (κ C.compactGrading).re = (γ C.compactGrading).re := by
    have he := (hsame (κ + D.rho)
      (C.realWeightSpace.add_mem hκreal C.isRealWeight_compactRho)).symm.trans
        (congrArg Complex.re hshifted)
    simp only [LinearMap.add_apply, Complex.add_re, X] at he
    linarith only [he]
  have hempty : s = ∅ := by
    by_contra hne
    have hpositive := Finset.sum_pos (fun a ha ↦ hs a ha)
      (Finset.nonempty_iff_ne_empty.mpr hne)
    have he := congrArg (fun z : C.Weight ↦ (z C.compactGrading).re) hκμ
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Complex.sub_re, Complex.re_sum] at he
    linarith only [hpositive, he, hκγ, hreverse]
  have hκ₀ : κ = μ := by simpa only [hempty, Finset.sum_empty, sub_zero] using hκμ
  exact ⟨hempty, hκ₀⟩

/-- The weak form of the grading inequality for a mixed exterior term. -/
theorem exteriorWeightWeylOrbit_re_grading_le
    {J : Type*} [Fintype J] [DecidableEq J] (ν : J → C.Weight)
    (e : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ⊕ J ≃
      {α : Φ // Q.C.rootBase.IsPos α})
    (he : ∀ a, C.root (e a).val =
      Sum.elim (fun α : {α : D.h.root // 0 < (α.1 D.positiveElement).re} ↦ α.1.1.toLinear) ν a)
    (s : Finset J) (hs : ∀ a ∈ s, 0 < (ν a C.compactGrading).re)
    (μ «λ» γ κ : C.Weight) («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (hκμ : κ = μ - ∑ a ∈ s, ν a)
    (hγ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (γ (D.coroot α)).re)
    (hκ : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      α.1 C.compactGrading = 0 → 0 ≤ (κ (D.coroot α)).re)
    (w : (R).weylGroup) (hw : (κ + D.rho).comp j = w • ((γ + D.rho).comp j))
    (hz : ∀ H : D.h, (H : K) ∈ center ℂ K → κ H = γ H) :
    (γ C.compactGrading).re ≤ (μ C.compactGrading).re := by
  exact (C.exteriorWeightWeylOrbit_re_grading_le_and_eq ν e he s hs μ «λ» γ κ «hλ» hq
    hκμ hγ hκ w hw hz).1

end BottomLayerCartan
end ClassicalFPP
