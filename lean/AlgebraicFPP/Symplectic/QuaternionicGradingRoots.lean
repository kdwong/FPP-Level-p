import ClassicalFPP.NegativeGradingRoot
import ClassicalFPP.NegativeRoot
import ClassicalFPP.SectionFiveQuaternionicCompatiblePositiveCartan
import ClassicalFPP.SectionFiveQuaternionicRootHalfSum
import ClassicalFPP.SectionFiveQuaternionicFullGradingReal
import ClassicalFPP.SectionFiveQuaternionicGradingReal

/-! Proper coarsenings of the quaternionic content grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

namespace LowerAxes
variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ
local notation "b" => originalQuaternionicFullWeightBasis p q

/-- Every nonnegative increasing function of the positive contents
defines a coarsening of the original parabolic. -/
theorem root_nonnegative (w : Fin p ⊕ Fin q → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hord : ∀ i j, (c) i ≤ (c) j → w i ≤ w j) (a : (C).h.root)
    (ha : 0 ≤ (a.1 (quaternionicFullCartanParameter ε hε (c))).re) :
    0 ≤ (a.1 (quaternionicFullCartanParameter ε hε w)).re := by
  have hx : a.1.toLinear ∈ symplecticCoordinateRoots (b) :=
    (originalQuaternionicFull_rootSystem_range p q) ▸ ⟨a, rfl⟩
  obtain ⟨i, j, _, he⟩ := hx
  have eval (d : Fin p ⊕ Fin q → ℝ) :
      a.1 (quaternionicFullCartanParameter ε hε d) =
      signedCoordinateVector (b) i (quaternionicFullCartanParameter ε hε d) -
      signedCoordinateVector (b) j (quaternionicFullCartanParameter ε hε d) :=
    DFunLike.congr_fun he _
  rw [eval] at ha ⊢
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [signedCoordinateVector, Sum.elim_inl, Sum.elim_inr,
        LinearMap.neg_apply, Complex.sub_re, Complex.neg_re,
        originalQuaternionicFullWeightBasis_parameter, Complex.ofReal_re] at ha ⊢
  · exact sub_nonneg.mpr (hord j i (sub_nonneg.mp ha))
  · linarith [hw i,hw j]
  · linarith [quaternionicContentCoordinates_pos hα hβ i,
      quaternionicContentCoordinates_pos hα hβ j]
  · exact sub_nonneg.mpr (neg_le_neg (hord i j (neg_le_neg_iff.mp (sub_nonneg.mp ha))))

/-- Degree zero on a lower set of contents. On the complement the
original grading is unchanged, so the relative nilradical belongs
entirely to the retained factor. -/
def cut (S : Set ℝ) (i : Fin p ⊕ Fin q) : ℝ :=
  if (c) i ∈ S then 0 else (c) i

theorem cut_nonnegative {S : Set ℝ} (hS : IsLowerSet S)
    (a : (C).h.root) (ha : 0 ≤ (a.1 (quaternionicFullCartanParameter ε hε (c))).re) :
    0 ≤ (a.1 (quaternionicFullCartanParameter ε hε (cut α β S))).re := by
  refine root_nonnegative α β hα hβ _ (fun i ↦ ?_) ?_ a ha
  · unfold cut
    split
    · exact le_rfl
    exact (quaternionicContentCoordinates_pos hα hβ i).le
  intro i j hij
  unfold cut
  by_cases hj : (c) j ∈ S
  · rw [if_pos hj,if_pos (hS hij hj)]
  rw [if_neg hj]
  split
  · exact (quaternionicContentCoordinates_pos hα hβ j).le
  exact hij

theorem cut_proper {S : Set ℝ} {r t : ℕ} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
    (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range e) (hn : ¬Function.Surjective e) :
    nonnegativeRootSubalgebra (C).h
      (quaternionicFullCartanParameter ε hε (cut α β S)) ≠ ⊤ := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ Set.range e :=
    Classical.byContradiction fun h ↦ hn fun i ↦ Classical.byContradiction fun hi ↦ h ⟨i,hi⟩
  have hx : (c) i ∉ S := fun h ↦ hi ((hsel i).mp h)
  let H := quaternionicFullCartanParameter ε hε (cut α β S)
  have hf : (b) i H ≠ 0 := by
    dsimp only [H]
    rw [originalQuaternionicFullWeightBasis_parameter]
    simp [cut,hx,(quaternionicContentCoordinates_pos hα hβ i).ne']
  obtain ⟨a,ha⟩ := exists_negative_root_of_grading (C).rootSystem (H := H)
    (quaternionicFullCartan_root_grading_real ε hε (cut α β S)) ((b) i) hf
  exact negative_root_proper (C) H a ha

end LowerAxes
end ClassicalFPP.SectionFive
