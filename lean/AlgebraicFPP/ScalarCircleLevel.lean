import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleLowest

/-! The first noncompact level at a fixed scalar degree. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
namespace ABPTV.ScalarCircle

variable {A g J l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (R : P.pairCoordinates.Presentation)
  [Group J] [LieRing l] [LieAlgebra ℂ l] {Q : HarishChandraPair J l}
  (D : CompactWeightData P) (q : R.K × ℂˣ →* J) (a : ℕ)
  (X : HC.{0} R.pair) (Y : HC.{0} Q)

/-- The sum of the full isotypic spaces of the lowest types of prescribed
scalar degree and of their constituents after tensoring with the isotropy
representation. -/
def level (γ : Representation ℂ J D.noncompact) (c : ℝ) : Submodule ℂ Y.obj.V :=
  ⨆ (σ : CompactType A) (τ : Representation ℂ J (Fin σ.dim → ℂ)),
    ⨆ (_ : Above q a (R.action σ.action) τ ∧
      ∃ (δ : CompactType A) (π : Representation ℂ J (Fin δ.dim → ℂ)),
        Lowest R D q a Y c δ π ∧ (σ = δ ∨
          ∃ f : τ.IntertwiningMap (π.tprod γ), f.toLinearMap ≠ 0)),
      isotypic τ Y.obj.compactAction

variable {R D q a X Y} {e : X.obj.V ≃ₗ[ℂ] Y.obj.V}
  {γ : Representation ℂ J D.noncompact}

theorem neighbor_iff {δ σ : CompactType A}
    {π : Representation ℂ J (Fin δ.dim → ℂ)}
    {τ : Representation ℂ J (Fin σ.dim → ℂ)}
    (hq : Function.Surjective q)
    (hπ : Above q a (R.action δ.action) π)
    (hτ : Above q a (R.action σ.action) τ)
    (hγ : ∀ k t, γ (q (k,t)) = isotropyRepresentation R D k) :
    (∃ f : τ.IntertwiningMap (π.tprod γ), f.toLinearMap ≠ 0) ↔
      Neighbor R D δ σ :=
  (hπ.tensor _ _ hγ).extends_refl.occurs hq hτ

/-- The entire level is preserved, including all copies of each type. -/
theorem level_eq (h : Extends q a X.obj.compactAction Y.obj.compactAction e)
    (hq : Function.Surjective q)
    (hγ : ∀ k t, γ (q (k,t)) = isotropyRepresentation R D k) (c : ℝ) :
    level R D q a Y γ c = (firstLevel R D X).map e.toLinearMap := by
  apply le_antisymm
  · refine iSup_le fun σ ↦ iSup_le fun τ ↦ iSup_le ?_
    rintro ⟨hτ,δ,π,hδ,hn⟩
    have hπ := hδ.1
    have hl := (lowest_iff (R := R) (D := D) (X := X) (Y := Y) h hq hπ c).mp hδ
    have hn' : σ = δ ∨ Neighbor R D δ σ :=
      hn.imp_right (neighbor_iff hq hπ hτ hγ).mp
    intro w hw
    refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
    refine Submodule.mem_iSup_of_mem σ (Submodule.mem_iSup_of_mem
      (show ∃ δ, D.IsLowestJoint R X.obj.toJointRepresentation δ ∧
        (σ = δ ∨ Neighbor R D δ σ) from ⟨δ,hl,hn'⟩) ?_)
    exact (h.isotypic_iff hq hτ _).mp (by rwa [e.apply_symm_apply])
  · apply Submodule.map_le_iff_le_comap.mpr
    refine iSup_le fun σ ↦ iSup_le ?_
    rintro ⟨δ,hδ,hn⟩
    by_cases ho : X.obj.toJointRepresentation.ContainsType (R.action σ.action)
    · obtain ⟨τ,hτ⟩ := above_of_occurs (R := R) (X := X) (Y := Y) h hq ho
      obtain ⟨π,hπ⟩ := above_of_occurs (R := R) (X := X) (Y := Y) h hq hδ.1
      have hl := (lowest_iff (R := R) (D := D) (X := X) (Y := Y) h hq hπ c).mpr hδ
      have hn' := hn.imp_right (neighbor_iff hq hπ hτ hγ).mpr
      intro v hv
      change e v ∈ level R D q a Y γ c
      refine Submodule.mem_iSup_of_mem σ (Submodule.mem_iSup_of_mem τ ?_)
      exact Submodule.mem_iSup_of_mem ⟨hτ,δ,π,hl,hn'⟩ ((h.isotypic_iff hq hτ v).mpr hv)
    · have h₀ : ¬ Occurs (R.action σ.action) X.obj.compactAction := by
        rintro ⟨f,hf⟩
        exact ho ⟨f,fun hz ↦ hf (Representation.IntertwiningMap.toLinearMap_injective _ _ hz)⟩
      rw [isotypic_eq_bot_of_absent h₀]
      exact bot_le

end ABPTV.ScalarCircle
end ClassicalFPP
