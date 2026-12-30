import ClassicalFPP.SectionSevenDerivedPositive
import ClassicalFPP.SectionSevenTensorCenter
import ClassicalFPP.SectionSevenCyclicHighest
import TauCeti.Algebra.Lie.Submodule.Atom

/-! A highest vector of a reductive Lie algebra belongs to an
irreducible submodule. The centre acts by its character on the
cyclic submodule for the derived ideal. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [HasCentralRadical ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "S" => derivedSeries ℂ g 1
local notation "b" => h.comap (S).incl
local notation "i" => PositiveCartan.derivedCartanIncl h
private local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries h
private local instance : IsKilling ℂ S := isKilling_derivedSeries

variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule g M] [LieModule ℂ g M]

omit [Module.Finite ℂ M] in
theorem simple_of_derived {v : M}
    (hz : ∀ z ∈ center ℂ g, ∃ c : ℂ, ⁅z,v⁆ = c • v)
    (hv : v ≠ 0)
    (hir : LieModule.IsIrreducible ℂ (S) (LieSubmodule.lieSpan ℂ (S) {v})) :
    ∃ W : LieSubmodule ℂ g M, v ∈ W ∧ LieModule.IsIrreducible ℂ g W := by
  let N := LieSubmodule.lieSpan ℂ (S) {v}
  have hclosed (X : g) (y : M) (hy : y ∈ N) : ⁅X,y⁆ ∈ N := by
    have hx : X ∈ (center ℂ g).toSubmodule ⊔ (S).toSubmodule := by
      rw [center_sup_derived_toSubmodule]
      exact Submodule.mem_top
    obtain ⟨z,hz',d,hd,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc⟩ := hz z hz'
    rw [add_lie, central_on_span (S) hz' hc hy]
    exact N.add_mem (N.smul_mem c hy) (N.lie_mem (x := ⟨d,hd⟩) hy)
  let W : LieSubmodule ℂ g M := { N.toSubmodule with lie_mem := fun {X y} ↦ hclosed X y }
  have hW : v ∈ W := LieSubmodule.subset_lieSpan rfl
  have : Nontrivial W := ⟨⟨⟨v,hW⟩,0,fun he ↦ hv (congrArg Subtype.val he)⟩⟩
  refine ⟨W,hW,LieModule.IsIrreducible.mk fun U hU ↦ ?_⟩
  let T : LieSubmodule ℂ (S) N :=
    { U.toSubmodule with lie_mem := fun {X _} hy ↦ U.lie_mem (x := (X : g)) hy }
  rcases IsSimpleOrder.eq_bot_or_eq_top T with h | h
  · exact (hU (LieSubmodule.toSubmodule_injective
      (congrArg (fun A : LieSubmodule ℂ (S) N ↦ A.toSubmodule) h))).elim
  exact LieSubmodule.toSubmodule_injective
    (congrArg (fun A : LieSubmodule ℂ (S) N ↦ A.toSubmodule) h)

theorem simple_of_reductive_highest (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    {χ : Module.Dual ℂ h} {v : M}
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v) :
    ∃ W : LieSubmodule ℂ g M, v ∈ W ∧ LieModule.IsIrreducible ℂ g W := by
  obtain ⟨Hₛ,e,he,heH⟩ := PositiveCartan.exists_derivedElement_rootComparison h H
  let C : PositiveCartan S := ⟨(b),Hₛ,fun β ↦ by
    obtain ⟨α,rfl⟩ := e.surjective β
    rw [heH]
    exact hreg α⟩
  have hχ (Y : h) : ⁅(Y : g), v⁆ = χ Y • v := (LieModule.mem_weightSpace _ _).mp hv.2.1 Y
  refine simple_of_derived (fun z hz ↦ ?_) hv.1 ?_
  · let T : h := ⟨z,center_le_of_isCartanSubalgebra h hz⟩
    exact ⟨χ T,hχ T⟩
  let N := LieSubmodule.lieSpan ℂ (S) {v}
  let w : N := ⟨v, LieSubmodule.subset_lieSpan rfl⟩
  have hw : IsHighestWeightVector C.h (positiveRootSubalgebra C.h C.positiveElement)
      (χ.comp (i)) w := by
    refine ⟨fun heq ↦ hv.1 (congrArg Subtype.val heq),
      (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      exact Subtype.ext (hχ (i Y))
    intro X hX
    refine Subtype.ext (hv.2.2 (X : g) ?_)
    change (X : g) ∈ (positiveRootSubalgebra h H).toSubmodule
    rw [positive_derived h H Hₛ e he heH]
    exact ⟨X,hX,rfl⟩
  exact cyclic_simple C _ w hw (TauCeti.lieSpan_singleton_eq_top_of_lieSpan_eq rfl)

end ClassicalFPP.SectionSeven
