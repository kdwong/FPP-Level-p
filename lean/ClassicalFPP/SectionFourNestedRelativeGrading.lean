import ClassicalFPP.SectionFourNestedRelativeTriangular
import ClassicalFPP.SectionFourOrdinaryRootCentralProjection

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] ProperThetaStableParabolic.leviCartan_isCartan

private theorem eq_of_compl_inclusions {V : Type*} [AddCommGroup V] [Module ℂ V]
    {p q P Q : Submodule ℂ V} (h : IsCompl p q) (H : IsCompl P Q)
    (hp : p ≤ P) (hq : q ≤ Q) : p = P := by
  have hz : q ⊓ P = ⊥ := (H.disjoint.symm.mono_left hq).eq_bot
  calc
    p = p ⊔ q ⊓ P := by rw [hz, sup_bot_eq]
    _ = (p ⊔ q) ⊓ P := (sup_inf_assoc_of_le q hp).symm
    _ = P := by rw [h.sup_eq_top, top_inf_eq]

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

/-- The original fine grading, regarded in the existing outer Levi Cartan. -/
def nestedRelativeGrading (N : NestedNormalizedParabolicData Q₁ Q₂) : Q₂.leviCartan :=
  ⟨⟨Q₁.grading, N.levi_le (Q₁.cartan_le_levi Q₁.grading.property)⟩,
    by
      change (Q₁.grading : ℂ ⊗[ℝ] g₀) ∈ Q₂.C.h
      rw [← N.commonCartan]
      exact Q₁.grading.property⟩

theorem nestedRelative_root_eigenspace (N : NestedNormalizedParabolicData Q₁ Q₂)
    (a : Q₂.leviCartan → ℂ) (x : Q₂.l) (hx : x ∈ rootSpace Q₂.leviCartan a) :
    (x : ℂ ⊗[ℝ] g₀) ∈ Q₁.gradingAction.eigenspace (a (nestedRelativeGrading N)) := by
  rw [nestedRelative_ordinary_rootSpaces a] at hx
  apply Module.End.mem_eigenspace_iff.mpr
  exact congrArg (fun y : Q₂.l ↦ (y : ℂ ⊗[ℝ] g₀))
    ((mem_weightSpace a x).mp hx (nestedRelativeGrading N))

theorem nestedRelative_zero_grade_le (N : NestedNormalizedParabolicData Q₁ Q₂)
    (a : Module.Dual ℂ Q₂.leviCartan) (ha : (a (nestedRelativeGrading N)).re = 0) :
    (rootSpace Q₂.leviCartan (a : Q₂.leviCartan → ℂ)).toSubmodule ≤
      (Q₁.l.comap Q₂.l.incl).toSubmodule := by
  intro x hx
  change (x : ℂ ⊗[ℝ] g₀) ∈ Q₁.l.toSubmodule
  rw [Q₁.levi_eq_gradingPart]
  exact Submodule.mem_iSup_of_mem (a (nestedRelativeGrading N))
    (Submodule.mem_iSup_of_mem ha (nestedRelative_root_eigenspace N _ x hx))

/-- The relative positive root subalgebra is exactly the actual
intersection of the fine nilradical with the outer Levi. -/
theorem nestedRelative_positiveRootSubalgebra (N : NestedNormalizedParabolicData Q₁ Q₂) :
    positiveRootSubalgebra Q₂.leviCartan (nestedRelativeGrading N) =
      Q₁.u.comap Q₂.l.incl := by
  have hp : (positiveRootSubalgebra Q₂.leviCartan (nestedRelativeGrading N)).toSubmodule ≤
      (Q₁.u.comap Q₂.l.incl).toSubmodule := by
    change (⨆ a : Module.Dual ℂ Q₂.leviCartan,
      ⨆ (_ : 0 < (a (nestedRelativeGrading N)).re),
        rootSpace Q₂.leviCartan (a : Q₂.leviCartan → ℂ)).toSubmodule ≤
      (Q₁.u.comap Q₂.l.incl).toSubmodule
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    intro x hx
    change (x : ℂ ⊗[ℝ] g₀) ∈ Q₁.u.toSubmodule
    rw [Q₁.radical_eq_gradingPart]
    exact Submodule.mem_iSup_of_mem (a (nestedRelativeGrading N))
      (Submodule.mem_iSup_of_mem ha (nestedRelative_root_eigenspace N _ x hx))
  have hn : (nonnegativeRootSubalgebra Q₂.leviCartan (-(nestedRelativeGrading N))).toSubmodule ≤
      (Q₁.oppositeParabolic.comap Q₂.l.incl).toSubmodule := by
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    intro x hx
    have he := nestedRelative_root_eigenspace N (a : Q₂.leviCartan → ℂ) x hx
    have ha' : (a (nestedRelativeGrading N)).re ≤ 0 := by
      simpa only [map_neg, Complex.neg_re, neg_nonneg] using ha
    change (x : ℂ ⊗[ℝ] g₀) ∈ Q₁.l.toSubmodule ⊔ Q₁.oppositeRadical.toSubmodule
    rcases lt_or_eq_of_le ha' with hlt | hz
    · apply Submodule.mem_sup_right
      rw [Q₁.oppositeRadical_eq_gradingPart]
      exact Submodule.mem_iSup_of_mem (a (nestedRelativeGrading N))
        (Submodule.mem_iSup_of_mem hlt he)
    · apply Submodule.mem_sup_left
      rw [Q₁.levi_eq_gradingPart]
      exact Submodule.mem_iSup_of_mem (a (nestedRelativeGrading N))
        (Submodule.mem_iSup_of_mem hz he)
  apply LieSubalgebra.toSubmodule_injective
  exact eq_of_compl_inclusions
    (isCompl_positive_nonpositive_rootSubalgebra Q₂.leviCartan (nestedRelativeGrading N))
    (nestedRelative_isCompl_radical_oppositeParabolic N) hp hn

/-- Every element of the full outer-Levi enveloping centre has a fine-Levi
representative modulo the right ideal of the actual relative nilradical. -/
theorem nestedRelative_center_mem_levi_sup_radical
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q₂.l)) :
    z.val ∈ (TauCeti.UniversalEnvelopingAlgebra.map ℂ (Q₁.l.comap Q₂.l.incl).incl).toLinearMap.range ⊔
      Submodule.span ℂ {v : UniversalEnvelopingAlgebra ℂ Q₂.l |
        ∃ (x : Q₁.u.comap Q₂.l.incl) (w : UniversalEnvelopingAlgebra ℂ Q₂.l),
          v = UniversalEnvelopingAlgebra.ι ℂ (x : Q₂.l) * w} := by
  have h := central_mem_levi_sup_positive_of_ordinary_rootSpaces Q₂.leviCartan
    (nestedRelative_ordinary_rootSpaces (Q₂ := Q₂)) (nestedRelativeGrading N)
    (Q₁.l.comap Q₂.l.incl) (nestedRelative_zero_grade_le N) z
  dsimp only at h
  rw [nestedRelative_positiveRootSubalgebra N] at h
  exact h

end ClassicalFPP.SectionFour
