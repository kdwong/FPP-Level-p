import ClassicalFPP.PrescribedAdaptedPositiveCartan
import ClassicalFPP.SectionFiveQuaternionicOriginalCompactDominance
import ClassicalFPP.SectionFiveQuaternionicFactorRegular
import ClassicalFPP.SectionFiveQuaternionicSiteRootOrder

/-! Full positive systems compatible with the original compact positive roots. -/

noncomputable section

set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "h₀" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) :=
  isKilling_complexification

private local instance : IsKilling ℂ (originalQuaternionicSymplecticCartanPair p q).k :=
  originalQuaternionicCompact_isKilling p q

theorem exists_quaternionicParameter_compatibleRegularElement
    (a : Fin p ⊕ Fin q → ℝ)
    (hl : Antitone (fun i : Fin p ↦ a (.inl i)))
    (hr : Antitone (fun j : Fin q ↦ a (.inr j))) (hp : ∀ i, 0 ≤ a i) :
    ∃ V : h₀,
      (∀ γ : (h₀).root, (γ.1 V).re ≠ 0) ∧
      (∀ γ : (h₀).root, 0 < (γ.1 V).re →
        0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε a)).re) ∧
      ∀ γ : (T).root,
        0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re →
          0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm V)).re := by
  classical
  let e := originalQuaternionicCartanEquiv p q
  let H := quaternionicFullCartanParameter ε hε a
  let V₀ : h₀ := e (originalQuaternionicStandardPositiveElement p q)
  let I := {γ : (T).root //
    0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re}
  let f : I → Module.Dual ℂ h₀ := fun γ ↦
    (γ.val.1.toLinear).comp e.symm.toLinearMap
  have hH (γ : I) : 0 ≤ (f γ H).re := by
    change 0 ≤ (γ.val.1 (e.symm H)).re
    exact originalQuaternionicCompactParameter_dominant a hl hr hp γ.val γ.property
  have hV₀ (γ : I) : 0 < (f γ V₀).re := by
    change 0 < (γ.val.1 (e.symm V₀)).re
    have he : e.symm V₀ = originalQuaternionicStandardPositiveElement p q :=
      e.symm_apply_apply _
    simpa only [he] using γ.property
  obtain ⟨V, hreg, hadapt, hcompact⟩ :=
    exists_regular_adapted_element_prescribed h₀ H V₀ f hH hV₀
  refine ⟨V, hreg, hadapt, ?_⟩
  intro γ hγ
  exact hcompact ⟨γ, hγ⟩

/-- A compatible regular element can be chosen with its positive roots
nonnegative on the shifted sites of the prescribed two-row weight. -/
theorem exists_quaternionicSite_compatibleRegularElement
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    ∃ V : h₀,
      (∀ γ : (h₀).root, (γ.1 V).re ≠ 0) ∧
      (∀ γ : (h₀).root, 0 < (γ.1 V).re →
        0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε
          (quaternionicSiteCoordinates α β))).re) ∧
      ∀ γ : (T).root,
        0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re →
          0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm V)).re := by
  apply exists_quaternionicParameter_compatibleRegularElement (quaternionicSiteCoordinates α β)
  · have hs : StrictAnti (site α) := fun _ _ hij ↦ by
      have hh := site_spacing hα hij
      omega
    intro i j hij
    change (site α j : ℝ) ≤ (site α i : ℝ)
    exact_mod_cast hs.antitone hij
  · have hs : StrictAnti (site β) := fun _ _ hij ↦ by
      have hh := site_spacing hβ hij
      omega
    intro i j hij
    change (site β j : ℝ) ≤ (site β i : ℝ)
    exact_mod_cast hs.antitone hij
  · intro i
    change (0 : ℝ) ≤ ((Sum.elim (site α) (site β) i : ℕ) : ℝ)
    exact Nat.cast_nonneg _

theorem exists_quaternionicContent_compatibleRegularElement
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    ∃ V : h₀,
      (∀ γ : (h₀).root, (γ.1 V).re ≠ 0) ∧
      (∀ γ : (h₀).root, 0 < (γ.1 V).re →
        0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε
          (quaternionicContentCoordinates α β))).re) ∧
      ∀ γ : (T).root,
        0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re →
          0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm V)).re := by
  obtain ⟨V, hreg, hsite, hcompact⟩ :=
    exists_quaternionicSite_compatibleRegularElement α β hα hβ
  refine ⟨V, hreg, ?_, hcompact⟩
  intro γ hγ
  exact quaternionicSite_nonnegative_implies_content_nonnegative hα hβ γ (hsite γ hγ)

/-- A regular full Cartan element adapted to the content grading and compatible
with the fixed positive system of the original compact Cartan. -/
def quaternionicContentCompatiblePositiveCartan
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    PositiveCartan (ℂ ⊗[ℝ] g₀) where
  h := h₀
  positiveElement :=
    (exists_quaternionicSite_compatibleRegularElement α β hα hβ).choose
  regular :=
    (exists_quaternionicSite_compatibleRegularElement α β hα hβ).choose_spec.1

theorem quaternionicContentCompatiblePositiveCartan_sites
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).h.root)
    (hγ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).rootBase.IsPos γ) :
    0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε (quaternionicSiteCoordinates α β))).re := by
  have hp := ((quaternionicContentCompatiblePositiveCartan α β hα hβ).rootBase_isPos_iff γ).mp hγ
  exact (exists_quaternionicSite_compatibleRegularElement α β hα hβ).choose_spec.2.1 γ hp

theorem quaternionicContentCompatiblePositiveCartan_adapted
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).h.root)
    (hγ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).rootBase.IsPos γ) :
    0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε
      (quaternionicContentCoordinates α β))).re := by
  exact quaternionicSite_nonnegative_implies_content_nonnegative hα hβ γ
    (quaternionicContentCompatiblePositiveCartan_sites α β hα hβ γ hγ)

theorem quaternionicContentCompatiblePositiveCartan_compact_positive
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (T).root)
    (hγ : 0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re) :
    0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm
      (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement)).re :=
  (exists_quaternionicSite_compatibleRegularElement α β hα hβ).choose_spec.2.2 γ hγ

theorem quaternionicContentCompatiblePositiveCartan_compact_positive_iff
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (T).root) :
    0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm
      (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement)).re ↔
      0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re := by
  let V : T := (originalQuaternionicCartanEquiv p q).symm
    (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement
  constructor
  · intro hV
    by_contra hstd
    have hstdneg : (γ.1 (originalQuaternionicStandardPositiveElement p q)).re < 0 := by
      have hne := originalQuaternionicStandardPositiveElement_regular p q γ
      exact lt_of_le_of_ne (le_of_not_gt hstd) hne
    let η : (T).root := (IsKilling.rootSystem T).reflectionPerm γ γ
    have hroot : (η.1 : Module.Dual ℂ T) = -γ.1 :=
      (IsKilling.rootSystem T).root_eq_neg_iff.mpr rfl
    have hneg : 0 < (η.1 (originalQuaternionicStandardPositiveElement p q)).re := by
      change 0 < ((η.1 : Module.Dual ℂ T)
        (originalQuaternionicStandardPositiveElement p q)).re
      rw [hroot, LinearMap.neg_apply, Complex.neg_re]
      exact neg_pos.mpr hstdneg
    have hVneg := quaternionicContentCompatiblePositiveCartan_compact_positive
      α β hα hβ η hneg
    change 0 < ((η.1 : Module.Dual ℂ T) V).re at hVneg
    rw [hroot, LinearMap.neg_apply, Complex.neg_re] at hVneg
    have hVneg' : (γ.1 V).re < 0 := neg_pos.mp hVneg
    exact (not_lt_of_ge hV.le) hVneg'
  · exact quaternionicContentCompatiblePositiveCartan_compact_positive α β hα hβ γ

theorem quaternionicContentCompatiblePositiveCartan_compact_positiveSubalgebra
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    positiveRootSubalgebra T
      ((originalQuaternionicCartanEquiv p q).symm
        (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement) =
      positiveRootSubalgebra T (originalQuaternionicStandardPositiveElement p q) :=
  (positiveRootSubalgebra_eq_iff_root_signs T _ _).mpr
    (quaternionicContentCompatiblePositiveCartan_compact_positive_iff α β hα hβ)

end ClassicalFPP.SectionFive
