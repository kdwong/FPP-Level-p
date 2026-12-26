import ClassicalFPP.GradedCoinductionMultiplicity
import ClassicalFPP.NestedParabolicFinePairs
import ClassicalFPP.ParabolicCentralProjection
import ClassicalFPP.SectionFourNestedRelativeGrading
import ClassicalFPP.CompactParabolicDominance
import ClassicalFPP.SpectralPartEigenbasis
import ClassicalFPP.CompactFiniteMultiplicityCuts

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviCartan_isCartan

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} {Q₁ : ProperThetaStableParabolic P B₁}
  {Q₂ : ProperThetaStableParabolic P B₂} (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative
local notation "H" => nestedRelativeGrading N
local notation "D" => LieAlgebra.ad ℂ Q₂.l (H : Q₂.l)
local notation "S₋" => {z : ℂ | z.re < 0}
local notation "N₋" => (⨆ z ∈ S₋, (D).eigenspace z : Submodule ℂ Q₂.l)
local notation "𝔫₋" => Q₁.oppositeRadical.comap Q₂.l.incl

/-- A direction preserves the weak signs of the fine grading when each
joint adjoint weight of nonzero real fine degree has the corresponding
weak sign in that direction. -/
def PreservesRelativeGradingSigns (T : Q₂.l) : Prop :=
  ∀ (x : Q₂.l), x ≠ 0 → ∀ z w : ℂ,
    ⁅(H : Q₂.l), x⁆ = z • x → ⁅T, x⁆ = w • x →
      (0 < z.re → 0 ≤ w.re) ∧ (z.re < 0 → w.re ≤ 0)

/-- A lower bound on the absolute value of every nonzero real fine
adjoint degree in the outer Levi algebra. -/
def HasRelativeGradingGap (ε : ℝ) : Prop :=
  ∀ (x : Q₂.l), x ≠ 0 → ∀ z : ℂ, ⁅(H : Q₂.l), x⁆ = z • x →
    z.re = 0 ∨ ε ≤ z.re ∨ z.re ≤ -ε

theorem preservesRelativeGradingSigns_grading : N.PreservesRelativeGradingSigns (H : Q₂.l) := by
  intro x hx z w hz hw
  have h : z = w := (smul_left_injective ℂ hx) (hz.symm.trans hw)
  exact ⟨fun hz ↦ h ▸ hz.le, fun hz ↦ h ▸ hz.le⟩

/-- Weak sign inequalities on the ambient Cartan roots imply the
corresponding inequalities on the actual outer Levi. -/
theorem preservesRelativeGradingSigns_of_ambientRoots (T : Q₂.leviCartan)
    (hroots : ∀ α : Module.Dual ℂ Q₂.C.h, rootSpace Q₂.C.h (α : Q₂.C.h → ℂ) ≠ ⊥ →
      let H₀ : Q₂.C.h := ⟨(H : Q₂.l), (H).property⟩
      let T₀ : Q₂.C.h := ⟨(T : Q₂.l), T.property⟩
      (0 < (α H₀).re → 0 ≤ (α T₀).re) ∧ ((α H₀).re < 0 → (α T₀).re ≤ 0)) :
    N.PreservesRelativeGradingSigns (T : Q₂.l) := by
  let H₀ : Q₂.C.h := ⟨(H : Q₂.l), (H).property⟩
  let T₀ : Q₂.C.h := ⟨(T : Q₂.l), T.property⟩
  let A := LieAlgebra.ad ℂ 𝔤 (H₀ : 𝔤)
  let B := LieAlgebra.ad ℂ 𝔤 (T₀ : 𝔤)
  intro x hx z w hz hw
  have hx₀ : (x : 𝔤) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hz₀ : (x : 𝔤) ∈ A.eigenspace z := by
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [LieHom.map_lie, map_smul] using! congrArg Q₂.l.incl hz
  have hw₀ : (x : 𝔤) ∈ B.eigenspace w := by
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [LieHom.map_lie, map_smul] using! congrArg Q₂.l.incl hw
  have hsum (S : Set ℂ) (hS : ∀ α : Module.Dual ℂ Q₂.C.h,
      α H₀ = z → rootSpace Q₂.C.h (α : Q₂.C.h → ℂ) ≠ ⊥ → α T₀ ∈ S) :
      (x : 𝔤) ∈ ⨆ y ∈ S, B.eigenspace y := by
    have hle : A.eigenspace z ≤ ⨆ y ∈ S, B.eigenspace y := by
      change (LieAlgebra.ad ℂ 𝔤 (H₀ : 𝔤)).eigenspace z ≤ _
      rw [cartan_ad_eigenspace_eq_rootSum Q₂.C.h H₀ z]
      refine iSup_le fun α y hy ↦ ?_
      by_cases hα : rootSpace Q₂.C.h (α.val : Q₂.C.h → ℂ) = ⊥
      · have hy₀ : y = 0 := by simpa only [hα, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] using hy
        exact hy₀ ▸ Submodule.zero_mem _
      · exact Submodule.mem_iSup_of_mem (α.val T₀)
          (Submodule.mem_iSup_of_mem (hS α.val α.property hα)
            (Module.End.mem_eigenspace_iff.mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hy T₀)))
    exact hle hz₀
  have htest (S : Set ℂ) (hS : (x : 𝔤) ∈ ⨆ y ∈ S, B.eigenspace y) : w ∈ S := by
    by_contra hn
    exact hx₀ (Submodule.disjoint_def.mp (B.eigenspaces_iSupIndep.disjoint_biSup hn) _ hw₀ hS)
  constructor
  · intro hpos
    apply htest {y : ℂ | 0 ≤ y.re}
    exact hsum _ (fun α hα hne ↦ (hroots α hne).1 (hα.symm ▸ hpos))
  · intro hneg
    apply htest {y : ℂ | y.re ≤ 0}
    exact hsum _ (fun α hα hne ↦ (hroots α hne).2 (hα.symm ▸ hneg))

private theorem relativeNonnegativeRootSubalgebra_le_parabolic :
    (nonnegativeRootSubalgebra Q₂.leviCartan H).toSubmodule ≤ (R).parabolic.toSubmodule := by
  have hp : Q₁.q.toSubmodule = Q₁.gradingPart {z | 0 ≤ z.re} := by
    rw [Q₁.parabolic_eq_nonnegative_submodule, Q₁.gradingPart_eq_rootSum]
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq]
  rw [N.parabolic_eq]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup₂_le fun a ha x hx ↦ ?_
  change (x : 𝔤) ∈ Q₁.q.toSubmodule
  rw [hp]
  exact Submodule.mem_iSup_of_mem (a H)
    (Submodule.mem_iSup_of_mem ha (nestedRelative_root_eigenspace N _ x hx))

/-- The roots of negative fine degree in the outer Levi span the
intersection of the fine opposite nilradical with the outer Levi. -/
theorem relativeOppositeRootSubalgebra_eq :
    positiveRootSubalgebra Q₂.leviCartan (-H) = 𝔫₋ := by
  let p := (positiveRootSubalgebra Q₂.leviCartan (-H)).toSubmodule
  let q := (nonnegativeRootSubalgebra Q₂.leviCartan H).toSubmodule
  have hp : p ≤ (𝔫₋).toSubmodule := by
    conv_lhs => simp only [p, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    have hneg : (a H).re < 0 := by simpa only [map_neg, Complex.neg_re, neg_pos] using ha
    change (x : 𝔤) ∈ Q₁.oppositeRadical.toSubmodule
    rw [Q₁.oppositeRadical_eq_gradingPart]
    exact Submodule.mem_iSup_of_mem (a H)
      (Submodule.mem_iSup_of_mem hneg (nestedRelative_root_eigenspace N _ x hx))
  have hq : q ≤ (Q₁.q.comap Q₂.l.incl).toSubmodule := by
    simpa only [N.parabolic_eq] using N.relativeNonnegativeRootSubalgebra_le_parabolic
  have hdisj : q ⊓ (𝔫₋).toSubmodule = ⊥ :=
    ((nestedRelative_isCompl_parabolic_oppositeRadical N).disjoint.mono_left hq).eq_bot
  have hcompl : IsCompl p q := by
    simpa only [p, q, neg_neg] using isCompl_positive_nonpositive_rootSubalgebra Q₂.leviCartan (-H)
  apply LieSubalgebra.toSubmodule_injective
  calc
    p = p ⊔ q ⊓ (𝔫₋).toSubmodule := by rw [hdisj, sup_bot_eq]
    _ = (p ⊔ q) ⊓ (𝔫₋).toSubmodule := (sup_inf_assoc_of_le q hp).symm
    _ = (𝔫₋).toSubmodule := by rw [hcompl.sup_eq_top, top_inf_eq]

/-- The opposite relative nilradical has a basis of outer Levi Cartan
weight vectors, each of strictly negative fine degree. -/
theorem exists_relativeOppositeCartanWeightBasis :
    ∃ (J : Type u) (b : Module.Basis J ℂ (𝔫₋).toSubmodule)
      (v : J → Module.Dual ℂ Q₂.leviCartan), (∀ j, (v j H).re < 0) ∧
        ∀ j (T : Q₂.leviCartan), ⁅(T : Q₂.l), (b j : Q₂.l)⁆ = v j T • (b j : Q₂.l) := by
  let S : Set 𝔫₋ := {x | ∃ a : Module.Dual ℂ Q₂.leviCartan,
    (a H).re < 0 ∧ (x : Q₂.l) ∈ rootSpace Q₂.leviCartan (a : Q₂.leviCartan → ℂ)}
  have hspan : ⊤ ≤ Submodule.span ℂ S :=
    ParabolicPBW.root_vectors_span_subalgebra Q₂.leviCartan 𝔫₋ {a | (a H).re < 0} (by
      rw [← N.relativeOppositeRootSubalgebra_eq]
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq,
        map_neg, Complex.neg_re, neg_pos])
  let J := ↥((linearIndepOn_empty ℂ (id : 𝔫₋ → 𝔫₋)).extend (Set.empty_subset S))
  let b : Module.Basis J ℂ (𝔫₋).toSubmodule := Module.Basis.ofSpan hspan
  have hb (j : J) : ∃ a : Module.Dual ℂ Q₂.leviCartan,
      (a H).re < 0 ∧ (b j : Q₂.l) ∈ rootSpace Q₂.leviCartan (a : Q₂.leviCartan → ℂ) :=
    Module.Basis.ofSpan_subset hspan (Set.mem_range_self j)
  choose v hneg hv using hb
  refine ⟨J, b, v, hneg, fun j T ↦ ?_⟩
  have hx := hv j
  rw [nestedRelative_ordinary_rootSpaces] at hx
  exact (mem_weightSpace (v j) (b j : Q₂.l)).mp hx T

/-- The negative part of the fine grading on the actual outer Levi
complements the actual relative parabolic. -/
theorem isCompl_negativeRelativeGrading_parabolic :
    IsCompl N₋ (R).parabolic.toSubmodule := by
  have he (z : ℂ) {x : Q₂.l} (hx : x ∈ (D).eigenspace z) :
      (x : 𝔤) ∈ Q₁.gradingAction.eigenspace z := by
    exact Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx))
  have hneg : N₋ ≤ (Q₁.oppositeRadical.comap Q₂.l.incl).toSubmodule := by
    refine iSup₂_le fun z hz x hx ↦ ?_
    change (x : 𝔤) ∈ Q₁.oppositeRadical.toSubmodule
    rw [Q₁.oppositeRadical_eq_gradingPart]
    exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz (he z hx))
  have hroots : (positiveRootSubalgebra Q₂.leviCartan (-H)).toSubmodule ≤ N₋ := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    have hn : (a H).re < 0 := by simpa only [map_neg, Complex.neg_re, neg_pos] using ha
    rw [nestedRelative_ordinary_rootSpaces] at hx
    exact Submodule.mem_iSup_of_mem (a H) (Submodule.mem_iSup_of_mem hn
      (Module.End.mem_eigenspace_iff.mpr ((mem_weightSpace _ x).mp hx H)))
  rw [N.relativeOppositeRootSubalgebra_eq] at hroots
  rw [le_antisymm hneg hroots, N.parabolic_eq]
  exact (nestedRelative_isCompl_parabolic_oppositeRadical N).symm

/-- The fine action of the compact tangent Lie algebra in relative
induction is the original one after inclusion in the full ambient Lie algebra. -/
theorem relativeAmbient_inclusion_to_ambient (t : AlgebraicGroupLieAlgebra ℂ B₁) :
    Q₂.l.incl ((R).ambientPair.inclusion t) = Q₁.ambientPair.inclusion t := by
  let j := LieSubalgebra.inclusion Q₂.levi_le_parabolic
  calc
    _ = Q₂.q.incl (j ((R).ambientPair.inclusion t)) := rfl
    _ = Q₂.q.incl (N.fineOuterParabolicPair.inclusion t) :=
      congrArg Q₂.q.incl (DFunLike.congr_fun N.outerSection_inclusion t)
    _ = _ := DFunLike.congr_fun N.fineOuterParabolic_inclusion t

/-- The fine compact tangent lift of the grading remains the grading
element after passage to the outer Levi. -/
theorem relativeAmbient_inclusion_grading
    (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi) :
    (R).ambientPair.inclusion t = (H : Q₂.l) := by
  apply Subtype.ext
  exact (N.relativeAmbient_inclusion_to_ambient t).trans
    ((DFunLike.congr_fun Q₁.levi_inclusion t).symm.trans (congrArg Subtype.val ht))

/-- The normalized inflation adds the differential of the relative determinant
to a scalar action of a compact tangent vector. -/
theorem relativeNormalizedInflation_scalar (Z : GKModule.{u} Q₁.leviPair)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (s : ℂ)
    (hs : ∀ z, Z.action (Q₁.leviPair.inclusion t) z = s • z)
    (w : ((R).normalizedInflationFunctor.obj Z).V) :
    let T := (R).parabolicPair.inclusion t
    ((R).normalizedInflationFunctor.obj Z).action T w = (s + (R).determinant.differential T) • w := by
  let T := (R).parabolicPair.inclusion t
  let z : Z.V := w
  have he : (show Z.V from ((R).normalizedInflationFunctor.obj Z).action T z) =
      Z.action ((R).projection T) z + (R).determinant.differential T • z :=
    pairCharacterTwist_action (R).determinant
      ((restrictLieFunctor (R).projection (R).projection_inclusion (R).projection_adjoint).obj Z)
      T z
  have hp : (R).projection T = Q₁.leviPair.inclusion t :=
    DFunLike.congr_fun (R).projection_inclusion t
  rw [hp, hs, ← add_smul] at he
  exact he

/-- The grading of the fine parabolic bounds every nonzero grading
eigenvector of the actual relative normalized rational coinduction. -/
theorem relativeNormalizedCoinduction_eigenvalue_re_ge
    (Z : GKModule.{u} Q₁.leviPair)
    (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (r : ℂ) (v : ((R).normalizedCoinductionFunctor.obj Z).V)
    (hv : v ≠ 0)
    (he : ((R).normalizedCoinductionFunctor.obj Z).action (H : Q₂.l) v = r • v) :
    (s + (R).determinant.differential ((R).parabolicPair.inclusion t)).re ≤ r.re := by
  let Y := (R).normalizedInflationFunctor.obj Z
  let T := (R).parabolicPair.inclusion t
  have hi : (R).ambientPair.inclusion t = (T : Q₂.l) :=
    (DFunLike.congr_fun (R).parabolic_inclusion t).symm
  have hT : (T : Q₂.l) = (H : Q₂.l) :=
    hi.symm.trans (N.relativeAmbient_inclusion_grading t ht)
  have hy (w : Y.V) : Y.action T w = (s + (R).determinant.differential T) • w :=
    N.relativeNormalizedInflation_scalar Z t s (by rw [ht]; exact hs) w
  obtain ⟨I, b, wt, hb⟩ := LieCochain.exists_eigenbasis_of_spectral_part D S₋ N₋ rfl
  have e' : ((R).normalizedCoinductionFunctor.obj Z).action (T : Q₂.l) v = r • v := hT.symm ▸ he
  exact RationalCoinduction.coinduced_eigenvalue_re_ge (R).parabolic Y (R).ambient_bracket
    N.isCompl_negativeRelativeGrading_parabolic b wt T
    (fun i ↦ by rw [hT]; exact (hb i).2) (fun i ↦ (hb i).1)
    (s + (R).determinant.differential T) hy r v hv e'

/-- For the actual nested parabolics, normalized rational coinduction
has finite multiplicities at the fine compact group. -/
theorem finite_relativeNormalizedCoinduction_compactHom
    (hB₁ : AlgebraicPointsSeparate B₁) (Z : GKModule.{u} Q₁.leviPair)
    (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (hZ : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B₁ U), letI := c; letI := Z.coaction
        Module.Finite ℂ (Hom ℂ B₁ U Z.V))
    (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (c : TauCeti.Comodule ℂ B₁ U) :
    let X := (R).normalizedCoinductionFunctor.obj Z
    letI := c; letI := X.coaction; Module.Finite ℂ (Hom ℂ B₁ U X.V) := by
  let Y := (R).normalizedInflationFunctor.obj Z
  let T := (R).parabolicPair.inclusion t
  have hi : (R).ambientPair.inclusion t = (T : Q₂.l) :=
    (DFunLike.congr_fun (R).parabolic_inclusion t).symm
  have hT : (T : Q₂.l) = (H : Q₂.l) :=
    hi.symm.trans (N.relativeAmbient_inclusion_grading t ht)
  have hy (w : Y.V) : Y.action T w = (s + (R).determinant.differential T) • w :=
    N.relativeNormalizedInflation_scalar Z t s (by rw [ht]; exact hs) w
  have hY (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (d : TauCeti.Comodule ℂ B₁ V) :
      letI := d; letI := Y.coaction; Module.Finite ℂ (Hom ℂ B₁ V Y.V) :=
    finite_hom_twist_of_finiteMultiplicity hB₁ (R).determinant.value Z.coaction d hZ
  obtain ⟨I, b, wt, hb⟩ := LieCochain.exists_eigenbasis_of_spectral_part D S₋ N₋ rfl
  letI : Finite I := Module.Finite.finite_basis b
  letI := c
  exact RationalCoinduction.finite_compactHom_of_graded_coinduction
    (R).parabolic Y (R).ambient_bracket hB₁ N.isCompl_negativeRelativeGrading_parabolic b wt T
    (fun i ↦ by rw [hT]; exact (hb i).2) (fun i ↦ (hb i).1)
    t hi (s + (R).determinant.differential T) hy hY U

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
