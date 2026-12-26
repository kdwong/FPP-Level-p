import ClassicalFPP.ActiveLeviWeylChamber
import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.ChamberProjectionSupport
import ClassicalFPP.CompactReflectionExponential
import ClassicalFPP.CompactParabolicDominance
import ClassicalFPP.JointWeightBasisMatching
import ClassicalFPP.ParabolicCartanProjection
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.SectionFourSymplecticCartan

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "h" => Q.C.h
local notation "i" => C.includeCompact
local notation "H₊" => i C.positiveElement
local notation "V₊" => (positiveRootSubalgebra h H₊).toSubmodule
local notation "K₊" => (positiveRootSubalgebra D.h C.positiveElement).toSubmodule
local notation "Φ₊" => {α : (h).root // Q.C.rootBase.IsPos α}
local notation "Ψ₊" => {β : D.h.root // 0 < (β.1 D.positiveElement).re}

/-- The positive compact-Cartan weight subspace of the noncompact summand. -/
abbrev noncompactPositiveSubspace : Submodule ℂ 𝔤 := V₊ ⊓ P.p

private theorem positiveRootSubalgebra_eq_iSup_rootLines
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (H₀ : H) :
    (positiveRootSubalgebra H H₀).toSubmodule =
      ⨆ α : {α : H.root // 0 < (α.1 H₀).re},
        (rootSpace H (α.1.1 : H → ℂ)).toSubmodule := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    by_cases hn : rootSpace H (a : H → ℂ) = ⊥
    · rw [hn, LieSubmodule.bot_toSubmodule]
      exact bot_le
    · let χ : LieModule.Weight ℂ H L := ⟨a, hn⟩
      have ha₀ : a ≠ 0 := by intro he; simp [he] at ha
      have hχ : χ.IsNonZero := fun he ↦ ha₀ (DFunLike.coe_injective he)
      let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
      have haα : 0 < (α.1 H₀).re := ha
      exact le_iSup
        (fun β : {β : H.root // 0 < (β.1 H₀).re} ↦
          (rootSpace H (β.1.1 : H → ℂ)).toSubmodule) ⟨α, haα⟩
  · exact iSup_le fun α ↦ le_iSup_of_le α.1.1.toLinear
      (le_iSup_of_le α.2 le_rfl)

private theorem compactPositive_eigenspace_le (z : ℂ) (hz : 0 < z.re) :
    (LieAlgebra.ad ℂ K (C.positiveElement : K)).eigenspace z ≤ K₊ := by
  let E := LieAlgebra.ad ℂ K (C.positiveElement : K)
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ D.h // a C.positiveElement = t},
    (rootSpace D.h (a.1 : D.h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ E.eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    exact (C.compactRootSpace_lie_eq_smul a.1 hx C.positiveElement).trans
      (congrArg (fun c : ℂ ↦ c • x) a.2)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have hs := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ D.h K)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
    rw [← hs]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ D.h // b C.positiveElement =
      a C.positiveElement} ↦ (rootSpace D.h (b.1 : D.h → ℂ)).toSubmodule)
        ⟨a.toLinear, rfl⟩).trans (le_iSup V (a C.positiveElement))
  have he : V z = E.eigenspace z :=
    congrFun ((E.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z
  rw [← he]
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun a ↦ le_iSup_of_le a.1 (le_iSup_of_le (a.2.symm ▸ hz) le_rfl)

private theorem noncompact_lie_mem (x : K) (y : P.p) :
    ⁅(x : 𝔤), (y : 𝔤)⁆ ∈ P.p := by
  apply (SectionFour.cartan_noncompact_iff_theta_neg P _).mpr
  rw [LieEquiv.map_lie, P.complexificationTheta_fixed x.property,
    P.complexificationTheta_neg y.property, lie_neg]

private theorem fullPositive_eq_rootSum :
    V₊ = ⨆ α : Φ₊, (rootSpace h (α.1.1 : h → ℂ)).toSubmodule := by
  rw [positiveRootSubalgebra_eq_iSup_rootLines]
  let e : {α : (h).root // 0 < (α.1 H₊).re} ≃ Φ₊ :=
    Equiv.subtypeEquivRight fun α ↦ (C.positive_full α (C.root_restrict_ne_zero α)).symm
  exact e.iSup_congr fun _ ↦ rfl

private theorem compactPositive_eq_rootSum :
    K₊ = ⨆ α : Ψ₊, (rootSpace D.h (α.1.1 : D.h → ℂ)).toSubmodule := by
  rw [positiveRootSubalgebra_eq_iSup_rootLines]
  let e : {α : D.h.root // 0 < (α.1 C.positiveElement).re} ≃ Ψ₊ :=
    Equiv.subtypeEquivRight C.positive_compact
  exact e.iSup_congr fun _ ↦ rfl

private theorem compactPositive_in_fullPositive (x : K₊) : (x.1 : 𝔤) ∈ V₊ := by
  have hle : K₊ ≤ (V₊).comap (K).incl.toLinearMap := by
    rw [C.compactPositive_eq_rootSum]
    refine iSup_le fun α y hy ↦ ?_
    apply cartan_positive_eigenspace_le h H₊ ((C.positive_compact α.1).mpr α.2)
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H₊ : 𝔤), (y : 𝔤)⁆ = α.1.1 C.positiveElement • (y : 𝔤)
    rw [C.include_eq]
    exact congrArg (K).incl (C.compactRootSpace_lie_eq_smul α.1.1.toLinear hy C.positiveElement)
  exact hle x.property

private theorem compactRoot_lie_eq_smul_in_ambient (a : Module.Dual ℂ D.h)
    {x : K} (hx : x ∈ rootSpace D.h (a : D.h → ℂ)) (H : D.h) :
    ⁅(i H : 𝔤), (x : 𝔤)⁆ = a H • (x : 𝔤) := by
  rw [C.include_eq]
  exact congrArg (fun z : K ↦ (z : 𝔤)) (C.compactRootSpace_lie_eq_smul a hx H)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The positive full roots, counted on restriction to the compact Cartan,
are the disjoint union of the positive compact roots and the weights of
a basis of the positive noncompact subspace. -/
theorem exists_positiveRestrictedRootEquiv :
    ∃ (J : Type u) (_ : Fintype J) (b : Module.Basis J ℂ C.noncompactPositiveSubspace)
      (ν : J → C.Weight) (e : Ψ₊ ⊕ J ≃ Φ₊),
      (∀ j H, ⁅(i H : 𝔤), (b j : 𝔤)⁆ = ν j H • (b j : 𝔤)) ∧
      ∀ a, C.root (e a).1 = Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν a := by
  classical
  obtain ⟨bR, hbR⟩ := exists_basis_of_complex_rootSpaces h (fun α : Φ₊ ↦ α.val)
    Subtype.val_injective V₊ C.fullPositive_eq_rootSum
  obtain ⟨bK, hbK⟩ := exists_basis_of_rootLines D.h (fun α : Ψ₊ ↦ α.val)
    Subtype.val_injective K₊ C.compactPositive_eq_rootSum
    (fun α ↦ finrank_compactRootSpace α.val)
  let e₀ := Submodule.prodEquivOfIsCompl (K).toSubmodule P.p P.isCompl_k_p
  let N := C.noncompactPositiveSubspace
  let jK : K₊ →ₗ[ℂ] V₊ :=
    ((K).incl.toLinearMap.comp (K₊).subtype).codRestrict _ C.compactPositive_in_fullPositive
  let jN : N →ₗ[ℂ] V₊ := Submodule.inclusion inf_le_left
  let add := jK.coprod jN
  have hadd (q : K₊ × N) : (add q : 𝔤) = (q.1.1 : 𝔤) + (q.2 : 𝔤) := rfl
  have hadd_inj : Function.Injective add := by
    intro a b hab
    have he : e₀ (a.1.1, ⟨(a.2 : 𝔤), a.2.property.2⟩) =
        e₀ (b.1.1, ⟨(b.2 : 𝔤), b.2.property.2⟩) := by
      change (a.1.1 : 𝔤) + (a.2 : 𝔤) = (b.1.1 : 𝔤) + (b.2 : 𝔤)
      exact (hadd a).symm.trans ((congrArg (fun x : V₊ ↦ (x : 𝔤)) hab).trans (hadd b))
    have hp := e₀.injective he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp))
      (Subtype.ext (congrArg (fun q : K × P.p ↦ (q.2 : 𝔤)) hp))
  have hsplit (α : Φ₊) : ∃ (x : K₊) (y : N), add (x, y) = bR α ∧
      ∀ H : D.h, ⁅(i H : 𝔤), (y : 𝔤)⁆ = C.root α.val H • (y : 𝔤) := by
    let q := e₀.symm (bR α : 𝔤)
    have hq : (q.1 : 𝔤) + (q.2 : 𝔤) = (bR α : 𝔤) :=
      e₀.apply_symm_apply (bR α : 𝔤)
    have hstep (H : D.h) :
        (⁅(H : K), q.1⁆, ⟨⁅((H : K) : 𝔤), (q.2 : 𝔤)⁆,
          noncompact_lie_mem (H : K) q.2⟩) = C.root α.val H • q := by
      apply e₀.injective
      change (((⁅(H : K), q.1⁆ : K) : 𝔤) + ⁅((H : K) : 𝔤), (q.2 : 𝔤)⁆) =
        e₀ (C.root α.val H • q)
      rw [map_smul, show e₀ q = (bR α : 𝔤) from e₀.apply_symm_apply _]
      change ⁅((H : K) : 𝔤), (q.1 : 𝔤)⁆ + ⁅((H : K) : 𝔤), (q.2 : 𝔤)⁆ = _
      have hlie : ⁅(i H : 𝔤), (bR α : 𝔤)⁆ = C.root α.val H • (bR α : 𝔤) :=
        IsKilling.lie_eq_smul_of_mem_rootSpace (hbR α) (i H)
      calc
        _ = ⁅((H : K) : 𝔤), (q.1 : 𝔤) + (q.2 : 𝔤)⁆ :=
          (lie_add ((H : K) : 𝔤) (q.1 : 𝔤) (q.2 : 𝔤)).symm
        _ = _ := by simpa only [hq, C.include_eq] using hlie
    have hk (H : D.h) : ⁅(H : K), q.1⁆ = C.root α.val H • q.1 :=
      congrArg Prod.fst (hstep H)
    have hn (H : D.h) : ⁅(i H : 𝔤), (q.2 : 𝔤)⁆ = C.root α.val H • (q.2 : 𝔤) := by
      rw [C.include_eq]
      exact congrArg (fun t : K × P.p ↦ (t.2 : 𝔤)) (hstep H)
    have hz : 0 < (C.root α.val C.positiveElement).re :=
      (C.positive_full α.val (C.root_restrict_ne_zero α.val)).mp α.property
    have hx : q.1 ∈ K₊ := C.compactPositive_eigenspace_le _ hz
      (Module.End.mem_eigenspace_iff.mpr (hk C.positiveElement))
    have hy : (q.2 : 𝔤) ∈ V₊ := cartan_positive_eigenspace_le h H₊ hz
      (Module.End.mem_eigenspace_iff.mpr (hn C.positiveElement))
    exact ⟨⟨q.1, hx⟩, ⟨q.2, ⟨hy, q.2.property⟩⟩, Subtype.ext hq, hn⟩
  choose k n hkn hn using hsplit
  have hadd_surj : Function.Surjective add := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← bR.span_eq]
    exact Submodule.span_le.mpr fun _ ⟨α, hα⟩ ↦ ⟨(k α, n α), (hkn α).trans hα⟩
  let e := LinearEquiv.ofBijective add ⟨hadd_inj, hadd_surj⟩
  let p := (LinearMap.snd ℂ K₊ N).comp e.symm.toLinearMap
  have hp (α : Φ₊) : p (bR α) = n α := by
    exact congrArg Prod.snd (e.symm_apply_eq.mpr (hkn α).symm)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (p ∘ bR)) := by
    have hs : Function.Surjective p := fun y ↦ ⟨e (0, y), by simp [p]⟩
    rw [Set.range_comp, ← Submodule.map_span, bR.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hs]
  let J := ↥((linearIndepOn_empty ℂ (id : N → N)).extend (Set.empty_subset (Set.range (p ∘ bR))))
  let b : Module.Basis J ℂ N := Module.Basis.ofSpan hspan
  have hb (j : J) : b j ∈ Set.range (p ∘ bR) :=
    Module.Basis.ofSpan_subset hspan (Set.mem_range_self j)
  choose a ha using hb
  let ν (j : J) := C.root (a j).val
  have hν (j : J) (H : D.h) : ⁅(i H : 𝔤), (b j : 𝔤)⁆ = ν j H • (b j : 𝔤) := by
    rw [← ha j, Function.comp_apply, hp]
    exact hn (a j) H
  letI : Finite J := Module.Finite.finite_basis b
  letI : Fintype J := Fintype.ofFinite J
  have hV (H : D.h) (x : 𝔤) (hx : x ∈ V₊) : ⁅(i H : 𝔤), x⁆ ∈ V₊ := by
    have hle : V₊ ≤ (V₊).comap (LieAlgebra.ad ℂ 𝔤 (i H : 𝔤)) := by
      nth_rw 1 [C.fullPositive_eq_rootSum]
      refine iSup_le fun α y hy ↦ ?_
      change ⁅(i H : 𝔤), y⁆ ∈ V₊
      have hlie : ⁅(i H : 𝔤), y⁆ = (α.val.1 (i H)) • y :=
        IsKilling.lie_eq_smul_of_mem_rootSpace hy (i H)
      rw [hlie, C.fullPositive_eq_rootSum]
      exact Submodule.mem_iSup_of_mem α (Submodule.smul_mem _ _ hy)
    exact hle hx
  let d (H : D.h) : Module.End ℂ V₊ :=
    (LieAlgebra.ad ℂ 𝔤 (i H : 𝔤)).restrict (hV H)
  let F := (bK.prod b).map e
  let ω (j : Ψ₊ ⊕ J) : C.Weight := Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν j
  have hF (j : Ψ₊ ⊕ J) (H : D.h) : d H (F j) = ω j H • F j := by
    apply Subtype.ext
    change ⁅(i H : 𝔤), (F j : 𝔤)⁆ = ω j H • (F j : 𝔤)
    cases j with
    | inl α =>
      have he : (F (Sum.inl α) : 𝔤) = (bK α : K) := by
        change (e ((bK.prod b) (Sum.inl α)) : 𝔤) = _
        rw [Module.Basis.prod_apply]
        change (add (bK α, 0) : 𝔤) = _
        rw [hadd, Submodule.coe_zero, add_zero]
      rw [he]
      change ⁅(i H : 𝔤), ((bK α : K) : 𝔤)⁆ =
        (α.1.1.toLinear : C.Weight) H • ((bK α : K) : 𝔤)
      exact C.compactRoot_lie_eq_smul_in_ambient α.1.1.toLinear (hbK α) H
    | inr j =>
      have he : (F (Sum.inr j) : 𝔤) = (b j : 𝔤) := by
        change (e ((bK.prod b) (Sum.inr j)) : 𝔤) = _
        rw [Module.Basis.prod_apply]
        change (add (0, b j) : 𝔤) = _
        rw [hadd]
        change (0 : 𝔤) + (b j : 𝔤) = (b j : 𝔤)
        exact zero_add _
      rw [he]
      exact hν j H
  have hR (α : Φ₊) (H : D.h) : d H (bR α) = C.root α.val H • bR α := by
    apply Subtype.ext
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (hbR α) (i H)
  obtain ⟨f, hf⟩ := exists_equiv_of_simultaneousEigenbases d F bR
    (fun j ↦ ω j) (fun α ↦ C.root α.val) hF hR
  exact ⟨J, inferInstance, b, ν, f, hν, fun j ↦ DFunLike.coe_injective (hf j)⟩



set_option maxHeartbeats 1100000 in
/-- The positive parabolic degrees in a simultaneous weight basis of the
positive noncompact subspace give a basis of the actual noncompact radical. -/
theorem exists_noncompactRadicalBasis_of_positiveBasis
    {J : Type*} [Fintype J]
    (b : Module.Basis J ℂ C.noncompactPositiveSubspace) (ν : J → C.Weight)
    (hb : ∀ j H, ⁅(i H : 𝔤), (b j : 𝔤)⁆ = ν j H • (b j : 𝔤)) :
    ∃ c : Module.Basis {j : J // 0 < (ν j C.compactGrading).re} ℂ
        Q.noncompactRadicalSubspace,
      ∀ j, (((c j : Q.noncompactRadicalSubspace) : Q.u) : 𝔤) = (b j.val : 𝔤) := by
  classical
  let R := Q.noncompactRadicalSubspace
  let N := C.noncompactPositiveSubspace
  let p (j : J) := 0 < (ν j C.compactGrading).re
  let q (j : J) := ν j C.compactGrading
  have hpos : Q.u.toSubmodule ≤ V₊ := by
    have he : positiveRootSubalgebra h Q.C.positiveElement = positiveRootSubalgebra h H₊ :=
      (positiveRootSubalgebra_eq_iff_root_signs h Q.C.positiveElement H₊).mpr
        (fun α ↦ (Q.C.rootBase_isPos_iff α).symm.trans
          (C.positive_full α (C.root_restrict_ne_zero α)))
    rw [← he]
    exact Q.radical_le_positiveRootSubalgebra
  let toN : R →ₗ[ℂ] N :=
    ((Q.u.incl.toLinearMap).comp R.subtype).codRestrict _
      (fun x ↦ ⟨hpos (x : Q.u).property, x.property⟩)
  have htoN : Function.Injective toN := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ (z : 𝔤)) hxy))
  have heig (j : J) : (b j : 𝔤) ∈ Q.gradingAction.eigenspace (q j) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(Q.grading : 𝔤), (b j : 𝔤)⁆ = _
    rw [← C.grading_eq]
    exact hb j C.compactGrading
  let v (j : {j : J // p j}) : R :=
    ⟨⟨(b j.val : 𝔤), by
        change (b j.val : 𝔤) ∈ Q.u.toSubmodule
        rw [Q.radical_eq_gradingPart]
        exact Submodule.mem_iSup_of_mem (q j.val) (Submodule.mem_iSup_of_mem j.property (heig j.val))⟩,
      (b j.val).property.2⟩
  have hlin : LinearIndependent ℂ v :=
    (b.linearIndependent.comp Subtype.val Subtype.val_injective).of_comp toN
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    let a := b.repr (toN x)
    let xPos : R := ∑ j : {j : J // p j}, a j.val • v j
    let x₀ : 𝔤 := ∑ j ∈ Finset.univ.filter (fun j : J ↦ ¬ p j), a j • (b j : 𝔤)
    have hsum : ((x : Q.u) : 𝔤) = ((xPos : Q.u) : 𝔤) + x₀ := by
      have he : (∑ j : J, a j • (b j : 𝔤)) = ((x : Q.u) : 𝔤) := by
        change (∑ j : J, a j • (b j : 𝔤)) = N.subtype (toN x)
        simpa only [a, map_sum, map_smul, Submodule.subtype_apply] using
          congrArg N.subtype (b.sum_repr (toN x))
      have hxPos : ((xPos : Q.u) : 𝔤) = ∑ j : {j : J // p j}, a j.val • (b j.val : 𝔤) := by
        let l : R →ₗ[ℂ] 𝔤 := Q.u.incl.toLinearMap.comp R.subtype
        change l (∑ j : {j : J // p j}, a j.val • v j) = _
        simp only [map_sum, map_smul] <;> rfl
      have hsumPos : (∑ j ∈ Finset.univ.filter p, a j • (b j : 𝔤)) =
          ∑ j : {j : J // p j}, a j.val • (b j.val : 𝔤) :=
        Finset.sum_subtype _ (fun j ↦ by simp) _
      rw [← he, hxPos, ← hsumPos]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ p
        (fun j : J ↦ a j • (b j : 𝔤))).symm
    have hx₀U : x₀ ∈ Q.u.toSubmodule := by
      rw [show x₀ = ((x : Q.u) : 𝔤) - ((xPos : Q.u) : 𝔤) from
        eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hsum.symm)]
      exact Submodule.sub_mem _ (x : Q.u).property (xPos : Q.u).property
    have hx₀L : x₀ ∈ Q.gradingPart {z : ℂ | ¬ 0 < z.re} := by
      apply Submodule.sum_mem
      intro j hj
      apply Submodule.smul_mem
      exact Submodule.mem_iSup_of_mem (q j)
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hj).2 (heig j))
    have hd : Disjoint Q.u.toSubmodule (Q.gradingPart {z : ℂ | ¬ 0 < z.re}) := by
      rw [Q.radical_eq_gradingPart]
      exact Q.gradingAction.eigenspaces_iSupIndep.disjoint_biSup_biSup
        (Set.disjoint_left.mpr fun z hz hn ↦ hn hz)
    have hz := Submodule.disjoint_def.mp hd x₀ hx₀U hx₀L
    have hx : x = xPos := Subtype.ext (Subtype.ext (by simpa only [hz, add_zero] using hsum))
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  exact ⟨Module.Basis.mk hlin hspan, fun j ↦
    congrArg (fun t : R ↦ ((t : Q.u) : 𝔤)) (Module.Basis.mk_apply hlin hspan j)⟩

/-- Every positive-grade noncompact weight of the matched basis pairs
strictly positively with the projected parameter. -/
theorem weightForm_lambdaA_pos_of_matched_noncompactPositive_grade
    {J : Type*} (ν : J → C.Weight) (e : Ψ₊ ⊕ J ≃ Φ₊)
    (he : ∀ a, C.root (e a).val = Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν a)
    («λ» : C.Weight) («hλ» : C.Dominant (fun _ ↦ True) «λ»)
    (hq : C.ContainsLambdaAParabolic «λ») (j : J)
    (hj : 0 < (ν j C.compactGrading).re) : 0 < D.weightForm «λ» (ν j) := by
  have he' : C.root (e (Sum.inr j)).val = ν j := he (Sum.inr j)
  rw [← he'] at hj ⊢
  apply C.weightForm_lambdaA_pos_of_positive_grading «λ» «hλ» hq
  simpa only [BottomLayerCartan.root, LinearMap.comp_apply, C.grading_eq,
    IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply] using hj


private theorem sum_evenFullRoot_eq_twice_positive
    (f : (h).root → ℝ) (hf : let _ := Q.C.rootSystem.indexNeg; ∀ α, f (-α) = f α) :
    (∑ α : (h).root, f α) = 2 * ∑ α : Φ₊, f α.val := by
  classical
  let _ := Q.C.rootSystem.indexNeg
  let p := Q.C.rootBase.IsPos
  let e : Equiv.Perm (h).root := Function.Involutive.toPerm (fun α ↦ -α) neg_neg
  let fPos (α : (h).root) := if p α then f α else 0
  let fNeg (α : (h).root) := if p α then 0 else f α
  have hsplit : (∑ α : (h).root, f α) = (∑ α : (h).root, fPos α) + ∑ α : (h).root, fNeg α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun α _ ↦ by by_cases hp : p α <;> simp [fPos, fNeg, hp])
  have he (α : (h).root) : fNeg (e α) = fPos α := by
    change (if Q.C.rootBase.IsPos (-α) then 0 else f (-α)) = _
    rw [RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α, hf]
    by_cases hp : Q.C.rootBase.IsPos α <;> simp [fPos, p, hp]
  have heq : (∑ α : (h).root, fNeg α) = ∑ α : (h).root, fPos α := by
    rw [← Fintype.sum_equiv e (fun α ↦ fNeg (e α)) fNeg (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl (fun α _ ↦ he α)
  have hpos : (∑ α : (h).root, fPos α) = ∑ α : Φ₊, f α.val := by
    dsimp only [fPos, p]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun α ↦ by simp) f
  rw [hsplit, heq, hpos, two_mul]

private theorem weightForm_signedFullRoot_eq_sum (ε : (h).root → ℝ)
    (y : C.Weight) (hy : C.IsRealWeight y) :
    D.weightForm ((signedFullRootWeight (Q := Q) ε).comp i) y =
      (1 / 4 : ℝ) * ∑ α : (h).root, ε α * D.weightForm (C.root α) y := by
  let y₀ := y.comp C.projectCompact
  obtain ⟨hy₀, hyθ⟩ := C.compactWeight_extension_real_and_fixed y hy
  have hres : y₀.comp i = y := by
    ext H
    exact congrArg y (C.projectCompact_include H)
  rw [← hres, ← C.thetaAveragedCartanForm_re_eq_compact
    (signedFullRootWeight_mem_rootSpan (Q := Q) ε) hy₀ hyθ,
    C.thetaAveragedCartanForm_signed]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [C.thetaAveragedCartanForm_re_eq_compact (Submodule.subset_span ⟨α, rfl⟩) hy₀ hyθ] <;> rfl

set_option maxHeartbeats 1500000 in
/-- On a direction nonnegative on the positive compact roots orthogonal to
the chamber projection, the residual estimate is bounded by the noncompact
absolute-value half-sum. Omitted positive noncompact weights may be
subtracted when they are nonorthogonal to the projection. -/
theorem weightForm_exteriorWeight_sub_projection_le_noncompactSupport
    {J : Type*} [Fintype J] [DecidableEq J] (ν : J → C.Weight)
    (e : Ψ₊ ⊕ J ≃ Φ₊)
    (he : ∀ a, C.root (e a).val = Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν a)
    (μ «λ» y : C.Weight) («hλ» : C.IsLambdaA μ «λ») (hy : C.IsRealWeight y)
    (hyc : ∀ α : Ψ₊, D.weightForm «λ» α.1.1.toLinear = 0 →
      0 ≤ D.weightForm α.1.1.toLinear y)
    (s : Finset J) (hs : ∀ j ∈ s, D.weightForm «λ» (ν j) ≠ 0) :
    D.weightForm (μ + D.rho - (∑ j ∈ s, ν j) - «λ») y ≤
      (1 / 2 : ℝ) * ∑ j : J, |D.weightForm (ν j) y| := by
  classical
  let B₀ := D.weightForm
  let pairing (v : C.Weight) := B₀ v y
  let active (v : C.Weight) : Prop := B₀ «λ» v = 0
  let p := Q.C.rootBase.IsPos
  let ε (α : (h).root) : ℝ := if p α then 1 else -1
  let εₐ (α : (h).root) : ℝ := if active (C.root α) then ε α else 0
  let value (v : C.Weight) := if active v then |pairing v| else pairing v
  let support (α : (h).root) :=
    if active (C.root α) then |pairing (C.root α)| else ε α * pairing (C.root α)
  have hρ := C.weightForm_signedFullRoot_eq_sum ε y hy
  rw [show signedFullRootWeight (Q := Q) ε = Q.C.rho from
    signedFullRootWeight_positive_eq_rho (Q := Q), C.rho_comp_includeCompact] at hρ
  have hρₐ := C.weightForm_signedFullRoot_eq_sum εₐ y hy
  change B₀ ((C.activeFullHalfSumFor Q.C.rootBase «λ»).comp i) y = _ at hρₐ
  have hbound := C.weightForm_lambdaResidual_le_activeHalfSum μ «λ» y «hλ» hy
  have hsupp :
      (∑ α : (h).root, support α) =
        (∑ α : (h).root, if active (C.root α) then |pairing (C.root α)| else 0) +
          (∑ α : (h).root, ε α * pairing (C.root α)) -
          ∑ α : (h).root, εₐ α * pairing (C.root α) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun α _ ↦ by
      by_cases hα : active (C.root α) <;> simp [support, εₐ, hα])
  have hybound : pairing (μ + D.rho - «λ») ≤
      (1 / 4 : ℝ) * (∑ α : (h).root, support α) - pairing D.rho := by
    change B₀ (μ + D.rho - «λ») y ≤ _ - B₀ D.rho y
    rw [hsupp]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, two_nsmul] at hbound ⊢
    linarith only [hbound, hρ, hρₐ]
  have heven : let _ := Q.C.rootSystem.indexNeg; ∀ α, support (-α) = support α := by
    let _ := Q.C.rootSystem.indexNeg
    change ∀ α : (h).root, support (-α) = support α
    intro α
    have hroot : C.root (-α) = -C.root α := by
      change (Q.C.rootSystem.root (-α)).comp i = -((Q.C.rootSystem.root α).comp i)
      rw [show Q.C.rootSystem.root (-α) = -Q.C.rootSystem.root α from
        Q.C.rootSystem.root_eq_neg_iff.mpr rfl]
      rfl
    have hactive : active (C.root (-α)) ↔ active (C.root α) := by
      simp only [active, hroot, map_neg, neg_eq_zero]
    have hneg : pairing (C.root (-α)) = -pairing (C.root α) := by
      simp only [pairing, hroot, map_neg, LinearMap.neg_apply]
    have hpneg : p (-α) ↔ ¬ p α := RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α
    by_cases hα : p α
    · have hn : ¬ p (-α) := fun hz ↦ hpneg.mp hz hα
      simp only [support, hactive, hneg, abs_neg, ε, if_neg hn, if_pos hα,
        neg_one_mul, neg_neg, one_mul]
    · have hn : p (-α) := hpneg.mpr hα
      simp only [support, hactive, hneg, abs_neg, ε, if_pos hn, if_neg hα,
        neg_one_mul, one_mul]
  have hpos :
      (∑ α : Φ₊, support α.1) =
        (∑ α : Ψ₊, pairing α.1.1.toLinear) + ∑ j : J, value (ν j) := by
    have hpos (α : Φ₊) : support α.1 = value (C.root α.1) := by
      have hε : ε α.1 = 1 := if_pos α.2
      simp only [support, value, hε, one_mul]
    simp_rw [hpos]
    rw [← Fintype.sum_equiv e (fun a ↦ value (C.root (e a).val)) (fun α ↦ value (C.root α.val))
      (fun _ ↦ rfl)]
    simp only [he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    by_cases ha : active α.1.1.toLinear
    · rw [show value α.1.1.toLinear = |pairing α.1.1.toLinear| from if_pos ha,
        abs_of_nonneg (hyc α ha)]
    · exact if_neg ha
  have hcompact :
      pairing D.rho = (1 / 2 : ℝ) * ∑ α : Ψ₊, pairing α.1.1.toLinear := by
    unfold CompactWeightData.rho
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    change B₀ ((1 / 2 : ℝ) • ∑ α ∈ Finset.univ.filter
      (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re), α.1.toLinear) y = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply, pairing]
    congr 1
    exact Finset.sum_subtype _ (fun α ↦ by simp) (fun α : D.h.root ↦ B₀ α.1.toLinear y)
  rw [sum_evenFullRoot_eq_twice_positive (Q := Q) support heven, hpos, hcompact] at hybound
  have hnorm : (∑ j : J, value (ν j)) - 2 * ∑ j ∈ s, pairing (ν j) ≤
      ∑ j : J, |pairing (ν j)| := by
    have hfilter : Finset.univ.filter (fun j : J ↦ j ∈ s) = s := by
      ext j
      simp
    rw [Finset.mul_sum, ← hfilter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ s
    · have hnonactive : ¬ active (ν j) := hs j hj
      simp only [if_pos hj, value, if_neg hnonactive]
      linarith only [neg_le_abs (pairing (ν j))]
    · rw [if_neg hj, sub_zero]
      by_cases ha : active (ν j)
      · simp [value, ha]
      · simpa only [value, if_neg ha] using le_abs_self (pairing (ν j))
  change B₀ (μ + D.rho - (∑ j ∈ s, ν j) - «λ») y ≤ _
  have hsum : B₀ (∑ j ∈ s, ν j) y = ∑ j ∈ s, pairing (ν j) := by
    simp only [pairing, map_sum, LinearMap.sum_apply]
  change B₀ (μ + D.rho - «λ») y ≤ _ at hybound
  simp only [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, hsum] at hybound ⊢
  linarith only [hybound, hnorm]


/-- For every test function on restricted weights, the sum over the positive
noncompact weights is the full positive sum minus the compact positive sum,
with the multiplicities in the matched bases. -/
theorem sum_noncompactPositiveWeight_eq_full_sub_compact
    {J : Type*} [Fintype J] (ν : J → C.Weight) (e : Ψ₊ ⊕ J ≃ Φ₊)
    (he : ∀ a, C.root (e a).val = Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν a)
    (f : C.Weight → ℝ) :
    (∑ j : J, f (ν j)) =
      (∑ α : Φ₊, f (C.root α.val)) - ∑ α : Ψ₊, f α.1.1.toLinear := by
  have hsum := Fintype.sum_equiv e
    (fun a ↦ f (Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν a))
    (fun α ↦ f (C.root α.val)) (fun a ↦ congrArg f (he a).symm)
  rw [Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr] at hsum
  linarith only [hsum]

/-- At the parabolic grading element, the positive noncompact weights
already have nonnegative real evaluations. -/
theorem sum_abs_noncompactPositiveWeight_at_grading
    {J : Type*} [Fintype J] (ν : J → C.Weight) (e : Ψ₊ ⊕ J ≃ Φ₊)
    (he : ∀ a, C.root (e a).val = Sum.elim (fun α : Ψ₊ ↦ α.1.1.toLinear) ν a) :
    (∑ j : J, |(ν j C.compactGrading).re|) = ∑ j : J, (ν j C.compactGrading).re := by
  apply Finset.sum_congr rfl
  intro j _
  have hj : C.root (e (Sum.inr j)).val = ν j := he (Sum.inr j)
  rw [← hj]
  apply abs_of_nonneg
  simpa only [BottomLayerCartan.root, LinearMap.comp_apply, C.grading_eq,
    IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply] using
    Q.adapted (e (Sum.inr j)).val (e (Sum.inr j)).property


include C in
private theorem exists_compactRootTriple (α : D.h.root) :
    ∃ (x : rootSpace D.h (α.1 : D.h → ℂ))
      (y : rootSpace D.h (fun H ↦ -α.1 H)),
      IsSl2Triple ((D.coroot α : D.h) : K) (x : K) (y : K) := by
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  let e : K := x
  let f : K := y
  let t : K := D.coroot α
  have hxe (H : D.h) : ⁅(H : K), e⁆ = α.1 H • e :=
    C.compactRootSpace_lie_eq_smul α.1.toLinear x.property H
  have hyf (H : D.h) : ⁅(H : K), f⁆ = -α.1 H • f :=
    C.compactRootSpace_lie_eq_smul (-α.1.toLinear) y.property H
  have ht : IsSl2Triple t e f := by
    refine ⟨?_, hxy, ?_, ?_⟩
    · intro hzero
      have he : D.coroot α = 0 := Subtype.ext hzero
      have hz := D.coroot_normalized α
      rw [he, map_zero] at hz
      exact (by norm_num : (0 : ℂ) ≠ 2) hz
    · rw [hxe (D.coroot α), D.coroot_normalized, two_smul, two_nsmul]
    · rw [hyf (D.coroot α), D.coroot_normalized, neg_smul, two_smul, two_nsmul]
  exact ⟨x, y, ht⟩

include C in
/-- The reflection in an original compact root is implemented by an
invertible operator in each finite-dimensional representation of the
compact Lie algebra. -/
theorem compactRoot_reflection_representation_intertwiner
    {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : K →ₗ⁅ℂ⁆ Module.End ℂ M) (α : D.h.root) :
    ∃ U : (Module.End ℂ M)ˣ, ∀ H : D.h,
      ρ ((H - α.1 H • D.coroot α : D.h) : K) * (U : Module.End ℂ M) =
        (U : Module.End ℂ M) * ρ (H : K) := by
  letI : LieRingModule K M := LieRingModule.compLieHom M ρ
  letI : LieModule ℂ K M := LieModule.compLieHom M ρ
  obtain ⟨x, y, ht⟩ := C.exists_compactRootTriple α
  let e : K := x
  let f : K := y
  have hn : (α.1 : D.h → ℂ) ≠ 0 := D.h.isNonZero_coe_root α
  have hneg : (fun H : D.h ↦ -α.1 H) ≠ 0 := by
    intro hz
    apply hn
    funext H
    exact neg_eq_zero.mp (congrFun hz H)
  have hxe (H : D.h) : ⁅(H : K), e⁆ = α.1 H • e :=
    C.compactRootSpace_lie_eq_smul α.1.toLinear x.property H
  have hyf (H : D.h) : ⁅(H : K), f⁆ = -α.1 H • f :=
    C.compactRootSpace_lie_eq_smul (-α.1.toLinear) y.property H
  have he : IsNilpotent (LieAlgebra.ad ℂ K e) :=
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace D.h hn x.property
  have hf₀ : IsNilpotent (LieAlgebra.ad ℂ K f) :=
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace D.h hneg y.property
  have hf : IsNilpotent (LieAlgebra.ad ℂ K (-f)) := by simpa only [map_neg] using hf₀.neg
  have heρ : IsNilpotent (ρ e) :=
    LieModule.isNilpotent_toEnd_of_mem_rootSpace (M := M) D.h hn x.property
  have hfρ₀ : IsNilpotent (ρ f) :=
    LieModule.isNilpotent_toEnd_of_mem_rootSpace (M := M) D.h hneg y.property
  have hfρ : IsNilpotent (ρ (-f)) := by simpa only [map_neg] using hfρ₀.neg
  obtain ⟨U, hU⟩ := exists_representation_reflection_intertwiner ρ ht he hf heρ hfρ
  exact ⟨U, fun H ↦ hU (H : K) (α.1 H) (hxe H) (hyf H)⟩


/-- The restricted roots, and hence all real compact weights, are real on the
normalized compact coroots. -/
theorem realWeight_compactCoroot_real (μ : C.Weight) (hμ : C.IsRealWeight μ)
    (α : D.h.root) : (μ (D.coroot α)).im = 0 := by
  have hroot (β : (h).root) : (C.root β (D.coroot α)).im = 0 := by
    let act := (LieAlgebra.ad ℂ 𝔤).comp (K).incl
    letI : LieRingModule K 𝔤 := LieRingModule.compLieHom 𝔤 act
    letI : LieModule ℂ K 𝔤 := LieModule.compLieHom 𝔤 act
    obtain ⟨x, y, ht⟩ := C.exists_compactRootTriple α
    obtain ⟨v, hv, hv₀⟩ := β.1.exists_ne_zero
    have hn : IsNilpotent (LieModule.toEnd ℂ K 𝔤 (x : K)) :=
      LieModule.isNilpotent_toEnd_of_mem_rootSpace (M := 𝔤) D.h
        (D.h.isNonZero_coe_root α) x.property
    apply imag_eq_zero_of_sl2_neutral_eigenvector ht hn _ v hv₀
    change ⁅((D.coroot α : K) : 𝔤), v⁆ = C.root β (D.coroot α) • v
    rw [← C.include_eq]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hv (i (D.coroot α))
  have hspan := C.realWeight_mem_span_restricted_roots μ hμ
  clear hμ
  induction hspan using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨β, rfl⟩ := hv
    exact hroot β
  | zero => simp
  | add a b _ _ ha hb => simp [LinearMap.add_apply, Complex.add_im, ha, hb]
  | smul t a _ ha =>
    change (((t : ℂ) * a (D.coroot α))).im = 0
    simp [Complex.mul_im, ha]

end ClassicalFPP.BottomLayerCartan
