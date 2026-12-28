import ClassicalFPP.SectionFourNormalizedStagesInput
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.OppositeInducedGrading
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanRootSpaces

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] ProperThetaStableParabolic.leviCartan_isCartan

private theorem isCompl_comap_of_kernel {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L M N : Submodule ℂ V) (f : Module.End ℂ V) (h : IsCompl M N)
    (hL : ∀ x, x ∈ L ↔ f x = 0)
    (hM : ∀ x ∈ M, f x ∈ M) (hN : ∀ x ∈ N, f x ∈ N) :
    IsCompl (M.comap L.subtype) (N.comap L.subtype) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply Subtype.ext
    exact Submodule.disjoint_def.mp h.disjoint x.val hx hy
  · rw [codisjoint_iff]
    apply top_unique
    intro x _
    have hx : x.val ∈ M ⊔ N := h.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
    have hf : f a + f b = 0 := (map_add f a b).symm.trans
      ((congrArg f he).trans ((hL x.val).mp x.property))
    have hfa : f a = 0 := Submodule.disjoint_def.mp h.disjoint (f a) (hM a ha) (by
      rw [eq_neg_of_add_eq_zero_left hf]
      exact N.neg_mem (hN b hb))
    have hfb : f b = 0 := by simpa only [hfa, zero_add] using hf
    exact Submodule.mem_sup.mpr
      ⟨⟨a, (hL a).mpr hfa⟩, ha, ⟨b, (hL b).mpr hfb⟩, hb, Subtype.ext he⟩

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

/-- The actual inner parabolic and its opposite radical are complementary
inside the actual reductive outer Levi. -/
theorem nestedRelative_isCompl_parabolic_oppositeRadical
    (N : NestedNormalizedParabolicData Q₁ Q₂) :
    IsCompl (Q₁.q.comap Q₂.l.incl).toSubmodule
      (Q₁.oppositeRadical.comap Q₂.l.incl).toSubmodule := by
  have hg : (Q₂.grading : ℂ ⊗[ℝ] g₀) ∈ Q₁.C.h := by
    rw [N.commonCartan]
    exact Q₂.grading.property
  let H : Q₁.l := ⟨Q₂.grading, Q₁.cartan_le_levi hg⟩
  exact isCompl_comap_of_kernel Q₂.l.toSubmodule Q₁.q.toSubmodule
    Q₁.oppositeRadical.toSubmodule (LieAlgebra.ad ℂ _ (Q₂.grading : ℂ ⊗[ℝ] g₀))
    Q₁.isCompl_parabolic_oppositeRadical
    (fun x ↦ Q₂.mem_levi_iff_grading_lie_eq_zero)
    (fun x hx ↦ Q₁.q.lie_mem (Q₁.levi_le_parabolic H.property) hx)
    (fun x hx ↦ Q₁.lie_mem_oppositeRadical H ⟨x, hx⟩)

/-- The actual relative radical and opposite parabolic are complementary
inside the outer Levi. -/
theorem nestedRelative_isCompl_radical_oppositeParabolic
    (N : NestedNormalizedParabolicData Q₁ Q₂) :
    IsCompl (Q₁.u.comap Q₂.l.incl).toSubmodule
      (Q₁.oppositeParabolic.comap Q₂.l.incl).toSubmodule := by
  have hg : (Q₂.grading : ℂ ⊗[ℝ] g₀) ∈ Q₁.C.h := by
    rw [N.commonCartan]
    exact Q₂.grading.property
  let H : Q₁.l := ⟨Q₂.grading, Q₁.cartan_le_levi hg⟩
  let Hq : Q₁.q := ⟨H.val, Q₁.levi_le_parabolic H.property⟩
  have hH : (Q₂.grading : ℂ ⊗[ℝ] g₀) ∈ Q₁.oppositeParabolic :=
    Submodule.mem_sup_left H.property
  exact isCompl_comap_of_kernel Q₂.l.toSubmodule Q₁.u.toSubmodule
    Q₁.oppositeParabolic.toSubmodule (LieAlgebra.ad ℂ _ (Q₂.grading : ℂ ⊗[ℝ] g₀))
    Q₁.isCompl_radical_oppositeParabolic
    (fun x ↦ Q₂.mem_levi_iff_grading_lie_eq_zero)
    (fun x hx ↦ by
      change ⁅(Q₂.grading : ℂ ⊗[ℝ] g₀), x⁆ ∈ Q₁.u
      have he : (Q₁.radicalAction Hq ⟨x, hx⟩ : ℂ ⊗[ℝ] g₀) =
          ⁅(Q₂.grading : ℂ ⊗[ℝ] g₀), x⁆ := Q₁.radical_lie Hq ⟨x, hx⟩
      exact he ▸ (Q₁.radicalAction Hq ⟨x, hx⟩).property)
    (fun x hx ↦ Q₁.oppositeParabolic.lie_mem hH hx)

/-- The existing actual Levi Cartan has ordinary root spaces, by its
injective inclusion into the ambient semisimple Cartan. No Killing-form
hypothesis is imposed on the reductive Levi. -/
theorem nestedRelative_ordinary_rootSpaces
    (α : Q₂.leviCartan → ℂ) :
    rootSpace Q₂.leviCartan α = weightSpace Q₂.l α := by
  letI := Q₂.leviCartan_isCartan
  exact rootSpace_eq_weightSpace_of_injective_into_cartan Q₂.l.incl Subtype.val_injective
    Q₂.C.h Q₂.leviCartan (fun _ h ↦ h) α

end ClassicalFPP.SectionFour
