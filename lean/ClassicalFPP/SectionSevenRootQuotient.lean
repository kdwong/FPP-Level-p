import ClassicalFPP.SectionSevenCyclicHighest
import ClassicalFPP.SectionFiveVermaRootRelations
import ClassicalFPP.SectionFiveVermaDual
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DominantVermaQuotient

/-! The dominant Verma quotient and its simple root relations. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "P" => positiveRootSubalgebra C.h C.positiveElement
local notation "B" => nonnegativeRootSubalgebra C.h C.positiveElement
local notation "N" => positiveRootSubalgebra C.h (-C.positiveElement)

open TauCeti.UniversalEnvelopingAlgebra

/-- A Borel character and the nonzero negative simple root vectors
defining its integrable highest-weight quotient. -/
structure RootQuotient (χ : Module.Dual ℂ C.h) where
  m : C.rootBase.support → ℕ
  hm : ∀ i, χ (IsKilling.coroot i.val.val) = (m i : ℂ)
  hb : C.h ≤ B
  hp : (P) ≤ B
  d : (B) →ₗ⁅ℂ⁆ Module.End ℂ ℂ
  hd : ∀ Y : C.h, d (C.h.inclusion hb Y) 1 = χ Y
  hdp : ∀ X : P, d ((P).inclusion hp X) 1 = 0
  F : C.rootBase.support → (N)
  root : ∀ i, F i ≠ 0 ∧ (F i : g) ∈ rootSpace C.h (-(i.val.val : C.h → ℂ))
  quotient :
    let v := compactLieInducedGenerator (B) d 1
    let J := Submodule.span (U) (Set.range fun i ↦ (ι (F i : g)) ^ (m i + 1) • v)
    J.mkQ v ≠ 0 ∧ Module.Finite ℂ (compactLieInducedModule (B) d ⧸ J)

variable {C} {χ : Module.Dual ℂ C.h}
    {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule g M] [LieModule ℂ g M]

namespace RootQuotient

theorem exists_of_highest {v : M} (hv : IsHighestWeightVector C.h (P) χ v) :
    Nonempty (RootQuotient C χ) := by
  choose m hm using fun i : C.rootBase.support ↦
    highest_weight_coroot_nat C.h C.positiveElement χ v hv i.val
      ((C.rootBase_isPos_iff i.val).mp (C.rootBase.isPos_of_mem_support i.property))
  obtain ⟨hb, hp, d, F, hd, hdp, hF, fin⟩ :=
    exists_nonzero_finite_verma_quotient_of_dominant_weight C.h C.positiveElement
      C.regular C.rootBase C.rootBase_isPos_iff χ m hm
  exact ⟨⟨m, hm, hb, hp, d, hd, hdp, F, hF, fin⟩⟩

variable (D : RootQuotient C χ)

abbrev v₀ := compactLieInducedGenerator (B) D.d (1 : ℂ)

abbrev relations : Submodule (U) (compactLieInducedModule (B) D.d) :=
  Submodule.span (U) (Set.range fun i ↦ (ι (D.F i : g)) ^ (D.m i + 1) • D.v₀)

abbrev space := compactLieInducedModule (B) D.d ⧸ D.relations

abbrev topVector : D.space := D.relations.mkQ D.v₀

theorem simple : IsSimpleModule (U) D.space :=
  finite_verma_simple C χ D.hb D.hp D.d D.hd D.hdp D.relations D.quotient.2 D.quotient.1

omit [Module.Finite ℂ M] in
theorem equivalence [LieModule.IsIrreducible ℂ g M] {v : M}
    (hv : IsHighestWeightVector C.h (P) χ v) :
    letI := asLieRingModule ℂ g D.space
    letI := asLieModule ℂ g D.space
    ∃ e : D.space ≃ₗ⁅ℂ,g⁆ M, e D.topVector = v := by
  let _ := asLieRingModule ℂ g D.space
  let _ := asLieModule ℂ g D.space
  let _ := D.simple
  let _ : LieModule.IsIrreducible ℂ g D.space :=
    (lieSubmoduleOrderIso (R := ℂ) (L := g) (M := D.space) (fun _ _ ↦ rfl)).isSimpleOrder
  refine exists_lieModuleEquiv_of_same_root_highestWeight C.h C.positiveElement C.regular χ
    D.topVector v ?_ hv
  refine ⟨D.quotient.1, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro Y
    exact (verma_quotient_generator_action (B) D.d D.relations (C.h.inclusion D.hb Y)).trans
      (congrArg (fun c : ℂ ↦ c • D.topVector) (D.hd Y))
  intro X hX
  exact (verma_quotient_generator_action (B) D.d D.relations
    ((P).inclusion D.hp ⟨X,hX⟩)).trans (by rw [D.hdp, zero_smul])

end RootQuotient

end ClassicalFPP.SectionSeven
