import ClassicalFPP.CohomologicalBottomLayerMap
import ClassicalFPP.OppositeInducedGrading

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem diagonal_grading {M V J : Type u} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup V] [Module ℂ V] [Zero J] (A : Module.End ℂ M)
    (E : M ≃ₗ[ℂ] (J →₀ V)) (s : ℂ) (deg : J → ℂ) (hpos : ∀ α ≠ 0, 0 < (deg α).re)
    (hdiag : ∀ m α, E (A m) α = (s + deg α) • E m α)
    (W : Submodule ℂ M) (hj : ∀ v, E.symm (Finsupp.single 0 v) ∈ W) :
    (⨆ a : ℂ, A.eigenspace a) = ⊤ ∧
      ∀ a : ℂ, a.re ≤ s.re → A.eigenspace a ≤ W := by
  classical
  let F := ⨆ a : ℂ, A.eigenspace a
  constructor
  · apply top_unique
    intro m _
    have hF (x : J →₀ V) : E.symm x ∈ F := by
      induction x using Finsupp.induction_linear with
      | zero => exact E.symm.map_zero.symm ▸ F.zero_mem
      | add x y hx hy => simpa only [map_add] using F.add_mem hx hy
      | single α v =>
        apply Submodule.mem_iSup_of_mem (s + deg α)
        apply Module.End.mem_eigenspace_iff.mpr
        apply E.injective
        apply Finsupp.ext
        intro β
        rw [hdiag, map_smul, Finsupp.smul_apply, E.apply_symm_apply]
        by_cases hβα : β = α
        · subst β
          rfl
        · simp only [Finsupp.single_eq_of_ne hβα, smul_zero]
    exact E.symm_apply_apply m ▸ hF (E m)
  · intro a ha m hm
    have hAm : A m = a • m := Module.End.mem_eigenspace_iff.mp hm
    have hjm : E.symm (Finsupp.single 0 (E m 0)) = m := by
      apply E.injective
      rw [E.apply_symm_apply]
      apply Finsupp.ext
      intro α
      by_cases he : α = 0
      · subst α
        simp only [Finsupp.single_eq_same]
      · have h := congrArg (fun m ↦ E m α) hAm
        rw [hdiag, map_smul, Finsupp.smul_apply] at h
        have hne : s + deg α - a ≠ 0 := by
          intro hz
          have hz' := congrArg Complex.re (sub_eq_zero.mp hz)
          rw [Complex.add_re] at hz'
          linarith [hpos α he]
        have hz : (s + deg α - a) • E m α = 0 := by rw [sub_smul, h, sub_self]
        exact (Finsupp.single_eq_of_ne he).trans ((smul_eq_zero.mp hz).resolve_left hne).symm
    exact (congrArg (fun x ↦ x ∈ W) hjm).mp (hj (E m 0))

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (Z : Representations.{u} Q.leviPair)

local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "IV" => compactLieInducedModule Q.oppositeParabolic (Q.normalizedOppositeAction Z)
local notation "U" => Q.oppositeInducedCompactSubmodule hC Z
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The infinitesimal compact Levi grading spans the normalized opposite
induction by its eigenspaces. Every eigenvector whose weight has real part
at most the inducing grading scalar belongs to the compact bottom-layer
coefficient space. -/
theorem oppositeInducedCompactSubmodule_contains_lowest_grading
    (H : AlgebraicGroupLieAlgebra ℂ B) (hH : Q.ambientPair.inclusion H = (Q.grading : ℂ ⊗[ℝ] g₀))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v) :
    letI := (I).coaction
    let A := CompactHecke.comoduleAction (I).V (toConv (tangentFunctional B H))
    (⨆ a : ℂ, A.eigenspace a) = ⊤ ∧
      ∀ a : ℂ, a.re ≤ s.re → A.eigenspace a ≤ LinearMap.range (U).inclusion := by
  classical
  let _ := (I).coaction
  let A := CompactHecke.comoduleAction (I).V (toConv (tangentFunctional B H))
  have hA (m : IV) : A m = ι (Q.grading : ℂ ⊗[ℝ] g₀) • m := by
    have h := LinearMap.congr_fun ((I).differential H) m
    change (I).action (Q.ambientPair.inclusion H) m = A m at h
    rw [hH] at h
    exact h.symm
  obtain ⟨J, deg, E, hzero, hpos, hj, hdiag⟩ := Q.exists_oppositeInducedGrading (L).action s hs
  refine diagonal_grading A E s deg hpos ?_ (LinearMap.range (U).inclusion) ?_
  · intro m α
    exact (congrArg (fun y ↦ E y α) (hA m)).trans (hdiag m α)
  · intro z
    let j := compactLieInducedGenerator Q.oppositeParabolic
      ((L).action.comp Q.oppositeLeviProjection)
    exact ⟨⟨j z, Q.normalizedOppositeGenerator_mem_compactSubmodule hC Z z⟩,
      (E.symm_apply_eq.mpr (hj z).symm).symm⟩

end ClassicalFPP.ProperThetaStableParabolic
