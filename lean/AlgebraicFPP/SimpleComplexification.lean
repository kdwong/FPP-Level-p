import AlgebraicFPP.RealIdealDescent
import Mathlib.Algebra.Lie.Killing

noncomputable section
open scoped TensorProduct ComplexConjugate
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV.Complexification

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
local notation "σ" => complexificationConjugation g
local notation "Ideals" => LieIdeal ℂ (ℂ ⊗[ℝ] g)

variable [FiniteDimensional ℝ g] [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

private theorem exists_simple_ideal (g : Type) [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] :
    ∃ J : LieIdeal ℂ (ℂ ⊗[ℝ] g), IsAtom J := by
  letI : Nontrivial g := IsSimple.nontrivial ℝ g
  by_contra! h
  have he : {J : LieIdeal ℂ (ℂ ⊗[ℝ] g) | IsAtom J} = ∅ := Set.eq_empty_of_forall_notMem h
  have ht : sSup {J : LieIdeal ℂ (ℂ ⊗[ℝ] g) | IsAtom J} = ⊤ :=
    IsSemisimple.sSup_atoms_eq_top
  rw [he, sSup_empty] at ht
  exact bot_ne_top ht

/-- The complexification of a real simple Lie algebra with nondegenerate
Killing form is either simple or the direct sum of two conjugate simple ideals. -/
theorem simple_or_conjugate_pair (g : Type) [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] :
    IsSimple ℂ (ℂ ⊗[ℝ] g) ∨
    ∃ J : LieIdeal ℂ (ℂ ⊗[ℝ] g), IsAtom J ∧ IsAtom (conjugate J) ∧
      IsCompl J (conjugate J) ∧ IsSimple ℂ J ∧ IsSimple ℂ (conjugate J) := by
  letI : Nontrivial g := IsSimple.nontrivial ℝ g
  obtain ⟨J, hJ⟩ := exists_simple_ideal g
  have htop := sup_conjugate J hJ.1
  by_cases hc : J = conjugate J
  · left
    have ht : J = ⊤ := by rwa [← hc,sup_idem] at htop
    have hna : ¬ IsLieAbelian (ℂ ⊗[ℝ] g) :=
      (IsKilling.isLieAbelian_iff_subsingleton ℂ (L := ℂ ⊗[ℝ] g)).not.mpr (not_subsingleton _)
    apply (isSimple_iff_of_not_isLieAbelian ℂ _ hna).mp
    exact isSimpleOrder_iff_isAtom_top.mpr (ht ▸ hJ)
  have hJ' := conjugate_atom hJ
  exact Or.inr ⟨J,hJ,hJ',⟨hJ.disjoint_of_ne hJ' hc,codisjoint_iff.mpr htop⟩,
    IsSemisimple.isSimple_of_isAtom J hJ, IsSemisimple.isSimple_of_isAtom _ hJ'⟩

end ClassicalFPP.ABPTV.Complexification
