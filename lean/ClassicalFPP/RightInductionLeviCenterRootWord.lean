import ClassicalFPP.RightInductionLeviCenterDisplacement
import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.CompactChamberHalfSum

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "hC" => C.ambientPoints
local notation "K" => P.compactLiePair hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "Neg" => {α : D.h.root // (α.1 D.positiveElement).re < 0}
local notation "Pos" => ↥(Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re))

private theorem fullRoot_vanishes_on_leviCenter (α : Q.C.h.root)
    (hα : (α.1 Q.grading).re = 0) (H : D.h)
    (hH : (j (C.includeCompact H)) ∈ Q.leviCenter) : C.root α H = 0 := by
  obtain ⟨x, hx, hx₀⟩ := α.1.exists_ne_zero
  have hxL : x ∈ Q.l := by
    have hle : (rootSpace Q.C.h (α.1 : Q.C.h → ℂ)).toSubmodule ≤ Q.l.toSubmodule := by
      rw [Q.levi_space]
      exact le_sup_of_le_right (le_iSup_of_le α (le_iSup_of_le hα le_rfl))
    exact hle hx
  have hc : ⁅(C.includeCompact H : 𝔤), x⁆ = 0 := by
    have h := (mem_maxTrivSubmodule ℂ Q.l Q.l _).mp hH (⟨x, hxL⟩ : Q.l)
    have he := congrArg (fun y : Q.l ↦ (y : 𝔤)) h
    have h' : ⁅x, (C.includeCompact H : 𝔤)⁆ = 0 := he
    rw [← lie_skew, h', neg_zero]
  have h := IsKilling.lie_eq_smul_of_mem_rootSpace hx (C.includeCompact H)
  change ⁅(C.includeCompact H : 𝔤), x⁆ = α.1 (C.includeCompact H) • x at h
  rw [hc] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hx₀

/-- A negative compact lowering root contributes either a positive
radical root or zero on the Levi centre. -/
private theorem compactLowering_leviCenter_word (α : Neg) :
    ∃ l : List Q.RadicalRoot,
      ∀ H : D.h, (j (C.includeCompact H)) ∈ Q.leviCenter →
        -(α.val.1 H) = (l.map fun β ↦ C.root β.val H).sum := by
  obtain ⟨β, hβ⟩ := C.exists_full_root_restricting_to_compact α.val
  have he (H : D.h) : (β.1 (C.includeCompact H) : ℂ) = α.val.1 H :=
    LinearMap.congr_fun hβ H
  have hgrade : (β.1 Q.grading).re ≤ 0 := by
    rw [← C.grading_eq, he]
    exact C.compactRoot_grading_nonpositive α.val α.property
  rcases lt_or_eq_of_le hgrade with hlt | hz
  · let w := -β.val
    have hw : w.IsNonZero := (Q.C.h.isNonZero_coe_root β).neg
    let β' : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    have hβ' : 0 < (β'.1 Q.grading).re := by
      change 0 < (-(β.1 Q.grading)).re
      rw [Complex.neg_re]
      exact neg_pos.mpr hlt
    refine ⟨[⟨β', hβ'⟩], fun H _ ↦ ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change -(α.val.1 H) = -(β.1 (C.includeCompact H))
    rw [he]
  · refine ⟨[], fun H hH ↦ ?_⟩
    change -(α.val.1 H) = 0
    rw [← he, show β.1 (C.includeCompact H) = 0 from C.fullRoot_vanishes_on_leviCenter β hz H hH,
      neg_zero]

private theorem compactRadicalRoot_lift_to_fullRadical (α : Pos) :
    ∃ β : Q.RadicalRoot, C.root β.val = α.val.1.toLinear := by
  obtain ⟨β, hβ⟩ := C.exists_full_root_restricting_to_compact α.val
  have hb : 0 < (β.1 Q.grading).re := by
    rw [← C.grading_eq, show β.1 (C.includeCompact C.compactGrading) =
      α.val.1 C.compactGrading from LinearMap.congr_fun hβ C.compactGrading]
    exact (Finset.mem_filter.mp α.property).2
  exact ⟨⟨β, hb⟩, hβ⟩

set_option maxHeartbeats 2200000 in
/-- On the Levi centre, every displacement extracted from the finite
coefficient is a nonnegative integral sum of restricted radical roots. -/
theorem RightInductionRootDisplacement.exists_leviCenter_radicalWord
    (b : C.RightInductionRootDisplacement) :
    ∃ l : List Q.RadicalRoot,
      ∀ H : D.h, (j (C.includeCompact H)) ∈ Q.leviCenter →
        (RightInductionRootDisplacement.weight C b) H = (l.map fun α ↦ C.root α.val H).sum := by
  classical
  choose lower hlower using C.compactLowering_leviCenter_word
  choose lift hlift using C.compactRadicalRoot_lift_to_fullRadical
  let l₁ := b.compactLowering.flatMap lower
  let l₂ := b.omittedExterior.toList.map lift
  let l₃ := b.negativeExterior.toList.map lift
  refine ⟨l₁ ++ b.oppositePBW ++ l₂ ++ l₃, ?_⟩
  intro H hH
  have h₁ (l : List Neg) :
      -((l.map fun a ↦ a.val.1.toLinear).sum H) =
        ((l.flatMap lower).map fun α ↦ C.root α.val H).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, LinearMap.add_apply, LieModule.Weight.toLinear_apply, neg_add]
      rw [hlower a H hH, ih]
  have h₂ (F : Finset Pos) :
      (∑ α ∈ F, α.val.1 H) =
        ((F.toList.map lift).map fun α ↦ C.root α.val H).sum := by
    rw [List.map_map, Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro α _
    exact (LinearMap.congr_fun (hlift α) H).symm
  have h₃ (l : List Q.RadicalRoot) :
      ((l.map fun α ↦ C.root α.val).sum) H = (l.map fun α ↦ C.root α.val H).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
  simp only [RightInductionRootDisplacement.weight, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, LieModule.Weight.toLinear_apply, List.map_append, List.sum_append,
    h₁, h₂, h₃, l₁, l₂, l₃]


/-- The parabolic grading belongs to the centre of the Levi algebra. -/
theorem compactGrading_into_leviCenter :
    j (C.includeCompact C.compactGrading) ∈ Q.leviCenter := by
  apply (mem_maxTrivSubmodule ℂ Q.l Q.l _).mpr
  intro x
  apply Subtype.ext
  change ⁅(x : 𝔤), (C.includeCompact C.compactGrading : 𝔤)⁆ = (0 : 𝔤)
  rw [C.grading_eq, ← lie_skew, Q.grading_centralizes_levi x, neg_zero]

/-- Every occurring compact highest weight differs from the shifted
prescribed weight on the Levi centre by a sum of radical roots.
Equality of real parts at the grading element forces equality on
the entire compact Cartan subspace central in the Levi. -/
theorem rightInduction_leviCenter_grading
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction)
    (n : ℕ) (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    ∃ l : List Q.RadicalRoot,
      (∀ H : D.h, j (C.includeCompact H) ∈ Q.leviCenter →
        η H - (ξ + C.noncompactShift) H = (l.map fun α ↦ C.root α.val H).sum) ∧
      ((ξ + C.noncompactShift) C.compactGrading).re ≤ (η C.compactGrading).re ∧
      (((ξ + C.noncompactShift) C.compactGrading).re = (η C.compactGrading).re ↔ l = []) := by
  obtain ⟨b, hb⟩ := C.exists_rightInduction_leviCenter_displacement Z param hχ τ ξ hτ hτocc
    n T hT η v hv hcart hpos f hf
  obtain ⟨l, hl⟩ := b.exists_leviCenter_radicalWord
  have he (H : D.h) (hH : j (C.includeCompact H) ∈ Q.leviCenter) :
      η H - (ξ + C.noncompactShift) H = (l.map fun α ↦ C.root α.val H).sum := by
    exact (hb H hH).trans (hl H hH)
  refine ⟨l, he, ?_⟩
  let H := C.compactGrading
  let a : Q.RadicalRoot → ℝ := fun α ↦ (C.root α.val H).re
  have ha (α : Q.RadicalRoot) : 0 < a α := by
    change 0 < (α.val.1 (C.includeCompact C.compactGrading)).re
    rw [C.grading_eq]
    exact α.property
  have hs (L : List Q.RadicalRoot) :
      ((L.map fun α ↦ C.root α.val H).sum).re = (L.map a).sum := by
    induction L with
    | nil => simp
    | cons β L ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih, a]
  have hnonneg (L : List Q.RadicalRoot) : 0 ≤ (L.map a).sum := by
    induction L with
    | nil => simp
    | cons β L ih =>
      exact add_nonneg (ha β).le ih
  have hgrade : (η H).re - ((ξ + C.noncompactShift) H).re = (l.map a).sum := by
    have h := congrArg Complex.re (he H C.compactGrading_into_leviCenter)
    simpa only [Complex.sub_re, hs] using h
  refine ⟨sub_nonneg.mp (hgrade ▸ hnonneg l), ?_⟩
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons β L =>
      have hpos' : 0 < ((β :: L).map a).sum := add_pos_of_pos_of_nonneg (ha β) (hnonneg L)
      rw [← hgrade, h, sub_self] at hpos'
      exact (lt_irrefl 0 hpos').elim
  · intro h
    rw [h, List.map_nil, List.sum_nil] at hgrade
    exact (sub_eq_zero.mp hgrade).symm
 
/-- The shifted inducing weight is a strict lower bound on real grading
in every cohomological degree other than the middle degree. Each omitted
positive root and each included negative root contributes its own positive
real grading to the defect. -/
theorem rightInduction_leviCenter_grading_strict_of_degree_ne
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z.coaction)
    (n : ℕ) (hn : n ≠ Q.degree)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (η : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = η A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    ((ξ + C.noncompactShift) C.compactGrading).re < (η C.compactGrading).re := by
  obtain ⟨b, hd, hb⟩ := C.exists_rightInduction_leviCenter_displacement_with_degree Z param hχ
    τ ξ hτ hτocc n T hT η v hv hcart hpos f hf
  have hrad (α : Q.RadicalRoot) : 0 ≤ (C.root α.val C.compactGrading).re := by
    change 0 ≤ (α.val.1 (C.includeCompact C.compactGrading)).re
    rw [C.grading_eq]
    exact α.property.le
  have hle := RightInductionRootDisplacement.exterior_re_le C b C.compactGrading
    C.compactRoot_grading_nonpositive hrad
  have hsum (s : Finset ↥(Finset.univ.filter
      (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re))) :
      0 ≤ ∑ α ∈ s, (α.val.1 C.compactGrading).re :=
    Finset.sum_nonneg fun α _ ↦ (Finset.mem_filter.mp α.property).2.le
  have hp : 0 < ((RightInductionRootDisplacement.weight C b) C.compactGrading).re := by
    apply lt_of_lt_of_le _ hle
    by_cases ho : b.omittedExterior.Nonempty
    · exact add_pos_of_pos_of_nonneg
        (Finset.sum_pos (fun α _ ↦ (Finset.mem_filter.mp α.property).2) ho)
        (hsum b.negativeExterior)
    · have hcard : b.omittedExterior.card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp ho)
      have hd' : b.negativeExterior.Nonempty := Finset.card_pos.mp (by omega)
      exact add_pos_of_nonneg_of_pos (hsum b.omittedExterior)
        (Finset.sum_pos (fun α _ ↦ (Finset.mem_filter.mp α.property).2) hd')
  have he := congrArg Complex.re (hb C.compactGrading C.compactGrading_into_leviCenter)
  rw [LinearMap.sub_apply, Complex.sub_re] at he
  exact sub_pos.mp (he.symm ▸ hp)

end ClassicalFPP.BottomLayerCartan
