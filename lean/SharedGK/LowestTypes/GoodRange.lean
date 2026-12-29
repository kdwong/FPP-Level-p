import SharedGK.Modules.Basic
import SharedGK.LowestTypes.AlgebraicActions
import SharedGK.Comparison.CanonicalRight
import SharedGK.Subquotients.SubquotientCriterion

/-! Identification of a selected constituent with an irreducible induced object. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace Langlands.HarishChandra.GK
universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}

/-- A nonzero comparison onto a simple object exhibits it as a subquotient. -/
theorem IsSubquotient.of_nonzero {X Y : GK.{u} P} [Simple X]
    (f : Y ⟶ X) (hf : f ≠ 0) : X.IsSubquotient Y :=
  ⟨Y, 𝟙 Y, f, inferInstance, epi_of_nonzero_to_simple hf⟩

/-- A simple subquotient of a simple module is the whole module up to isomorphism. -/
theorem IsSubquotient.nonempty_iso {X Y : GK.{u} P} [Simple X] [Simple Y]
    (h : X.IsSubquotient Y) : Nonempty (X ≅ Y) := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  have hq' : q ≠ 0 := by
    intro e
    exact id_nonzero X ((cancel_epi q).mp (by rw [Category.comp_id, comp_zero, e]))
  have hi' : i ≠ 0 := by
    intro e
    have hz : 𝟙 S = 0 := (cancel_mono i).mp (by rw [Category.id_comp, zero_comp, e])
    exact hq' ((Category.id_comp q).symm.trans (by rw [hz, zero_comp]))
  have := isIso_of_mono_of_nonzero hi'
  let := Simple.of_iso (asIso i)
  have := isIso_of_epi_of_nonzero hq'
  exact ⟨(asIso q).symm ≪≫ asIso i⟩

end Langlands.HarishChandra.GK

namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hb : RationalComodule.IsLinearlyReductive.{0} B)

local notation "H" => ambient P ha
local notation "R" => ambientPresentation P ha
local notation "I" => induced Q ha hb

/-- The resolution and adjunction description in the range hypotheses
is equivalent to isomorphism with the actual right derived functor. -/
theorem isCohomologicallyInduced_iff (n : ℕ) (Z : GK.{0} (levi Q hb))
    (X : GK.{0} H) :
    letI := R
    letI := restrictedPresentation Q hb
    Q.IsCohomologicallyInduced n Z X ↔ Nonempty (X ≅ I n Z) := by
  letI := R
  letI := restrictedPresentation Q hb
  refine (Q.isCohomologicallyInduced_iff_nonempty_iso_right n Z X).trans ?_
  let e := rightInductionIso Q ha hb n Z
  exact ⟨fun ⟨f⟩ ↦ ⟨f ≪≫ e⟩,
    fun ⟨f⟩ ↦ ⟨f ≪≫ e.symm⟩⟩

/-- The same equivalence on the underlying object of a Harish–Chandra module. -/
theorem isCohomologicallyInduced_iff_hc (n : ℕ) (Z : GK.{0} (levi Q hb))
    (X : HC.{0} H) :
    letI := R
    letI := restrictedPresentation Q hb
    Q.IsCohomologicallyInduced n Z X.obj ↔ Nonempty (X.obj ≅ I n Z) :=
  isCohomologicallyInduced_iff Q ha hb n Z X.obj

end ClassicalFPP.ABPTV
