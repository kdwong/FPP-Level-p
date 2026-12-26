import ClassicalFPP.SectionSevenHighestDual
import ClassicalFPP.SectionSevenNegativeMap
import ClassicalFPP.SectionSevenRootPowers
import ClassicalFPP.SectionFiveTensorHighestCoefficient
import TauCeti.Algebra.Lie.Submodule.Atom

/-! The highest tensor criterion from the defining relations for
a simple highest-weight module, with a prescribed leading coefficient. -/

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


variable {C} {χ ν : Module.Dual ℂ C.h}
  {M E : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule g M] [LieModule ℂ g M]
  [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]

theorem highest_tensor [LieModule.IsIrreducible ℂ g M]
    {v : M} (hv : IsHighestWeightVector C.h (P) χ v)
    {u : E} (hu : u ≠ 0) (hw : ∀ Y : C.h, ⁅(Y : g), u⁆ = ν Y • u)
    (rel : RaisingRelations C χ u) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector C.h (P) (χ + ν) t ∧
      ∃ l : Module.Dual ℂ M, l v = 1 ∧ tensorDualHomLinearEquiv M E t l = u := by
  obtain ⟨l,h1,hL,hgen⟩ := highest_dual (C := C) hv
  have := dual_lie_irreducible (k := ℂ) (g := g) (V := M)
  obtain ⟨f, he, hf⟩ := negative_map (C := oppositeCartan C) (χ := -χ)
    (v := l) hL u (RaisingRelations.opposite C rel)
  change ∀ X ∈ positiveRootSubalgebra C.h (- - C.positiveElement),
    ∀ x, ⁅X,f x⁆ = f ⁅X,x⁆ at hf
  rw [neg_neg] at hf
  have hnorm (Y : C.h) (X : g) (hX : X ∈ P) : ⁅(Y : g),X⁆ ∈ P :=
    (⨆ a : Module.Dual ℂ C.h, ⨆ (_ : 0 < (a C.positiveElement).re),
      rootSpace C.h (a : C.h → ℂ)).lie_mem (x := Y) hX
  obtain ⟨t, ht, eq⟩ := exists_tensor_highestWeight_with_coefficient
    C.h (P) (-χ) ν l hgen hnorm f (by rw [he]; exact hu) hf
      ((LieModule.mem_weightSpace _ _).mp hL.2.1) (by rw [he]; exact hw)
  refine ⟨t, ?_, l, h1, by rw [eq, he]⟩
  simpa only [sub_neg_eq_add, add_comm ν χ] using ht

theorem RaisingRelations.restrict {u : E} (rel : RaisingRelations C χ u)
    (W : LieSubmodule ℂ g E) (h : u ∈ W) :
    RaisingRelations C χ (⟨u,h⟩ : W) := by
  intro α ha m hm X hX
  apply Subtype.ext
  have hpow (n : ℕ) :
      (((LieModule.toEnd ℂ g W X ^ n) ⟨u,h⟩ : W) : E) =
        (LieModule.toEnd ℂ g E X ^ n) u := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, ← ih]
      rfl
  exact (hpow _).trans (rel α ha m hm X hX)

/-- No simplicity assumption on the ambient modules is required.
The tensor can be chosen in the product of the two cyclic submodules. -/
theorem highest_tensor_in_spans
    {v : M} (hv : IsHighestWeightVector C.h (P) χ v)
    {u : E} (hu : u ≠ 0) (hw : ∀ Y : C.h, ⁅(Y : g), u⁆ = ν Y • u)
    (rel : RaisingRelations C χ u) :
    ∃ t : (LieSubmodule.lieSpan ℂ g {v}) ⊗[ℂ] (LieSubmodule.lieSpan ℂ g {u}),
      IsHighestWeightVector C.h (P) (χ + ν) t := by
  let W := LieSubmodule.lieSpan ℂ g {v}
  let Z := LieSubmodule.lieSpan ℂ g {u}
  let x : W := ⟨v, LieSubmodule.subset_lieSpan rfl⟩
  let y : Z := ⟨u, LieSubmodule.subset_lieSpan rfl⟩
  have hx : IsHighestWeightVector C.h (P) χ x := by
    refine ⟨fun hz ↦ hv.1 (congrArg Subtype.val hz),
      (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      exact Subtype.ext ((LieModule.mem_weightSpace _ _).mp hv.2.1 Y)
    · intro X hX
      exact Subtype.ext (hv.2.2 X hX)
  have := cyclic_simple C χ x hx (TauCeti.lieSpan_singleton_eq_top_of_lieSpan_eq rfl)
  have hy : y ≠ 0 := fun h ↦ hu (congrArg Subtype.val h)
  obtain ⟨t,ht,_⟩ := highest_tensor (C := C) (ν := ν) hx hy
    (fun Y ↦ Subtype.ext (hw Y)) (rel.restrict Z y.property)
  exact ⟨t,ht⟩

end ClassicalFPP.SectionSeven
