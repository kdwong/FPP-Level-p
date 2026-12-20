import ClassicalFPP.SectionFiveExchangeOrderedLie
import ClassicalFPP.SectionFiveMinusculeIndependentLines
import ClassicalFPP.SectionFiveHighestEquivalence
import ClassicalFPP.HighestVectorInjective
import ClassicalFPP.LieIrreduciblePullbackEquiv

/-! Highest-weight uniqueness in the original exchange coordinates. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

/-- The actual restriction to the established independent long-root algebra. -/
def exchangeIndependentModuleAction (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M] :
    G →ₗ⁅ℂ⁆ Module.End ℂ M :=
  (LieModule.toEnd ℂ exchangeLie M).comp minusculeIndependentLinesLieHom

/-- An original Lie map remains equivariant after the same independent-line
restriction on its source and target. -/
def exchangeIndependentHom {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
    [AddCommGroup N] [Module ℂ N] [LieRingModule exchangeLie N] [LieModule ℂ exchangeLie N]
    (j : M →ₗ⁅ℂ,exchangeLie⁆ N) :
    letI : LieRingModule G M := LieRingModule.compLieHom M (exchangeIndependentModuleAction M)
    letI : LieModule ℂ G M := LieModule.compLieHom M (exchangeIndependentModuleAction M)
    letI : LieRingModule G N := LieRingModule.compLieHom N (exchangeIndependentModuleAction N)
    letI : LieModule ℂ G N := LieModule.compLieHom N (exchangeIndependentModuleAction N)
    M →ₗ⁅ℂ,G⁆ N := by
  letI : LieRingModule G M := LieRingModule.compLieHom M (exchangeIndependentModuleAction M)
  letI : LieModule ℂ G M := LieModule.compLieHom M (exchangeIndependentModuleAction M)
  letI : LieRingModule G N := LieRingModule.compLieHom N (exchangeIndependentModuleAction N)
  letI : LieModule ℂ G N := LieModule.compLieHom N (exchangeIndependentModuleAction N)
  exact { j.toLinearMap with map_lie' := fun {X u} ↦ j.map_lie (minusculeIndependentLinesLieHom X) u }

variable {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
  [LieModule.IsIrreducible ℂ exchangeLie M]
  [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N]
  [LieRingModule exchangeLie N] [LieModule ℂ exchangeLie N]

/-- Every irreducible finite module of the prescribed exchange highest
weight embeds into any finite module containing a nonzero highest vector
of that same weight. The resulting map intertwines the original actions. -/
theorem exists_injective_lieHom_of_same_exchange_highest
    (A B : ℂ) (v : M) (w : N) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = (A * u + B * z) • v)
    (hwH : ∀ u z : ℂ, ⁅exchangeH u z, w⁆ = (A * u + B * z) • w)
    (hvE₀ : ⁅exchangeE 0, v⁆ = 0) (hvE₁ : ⁅exchangeE 1, v⁆ = 0)
    (hwE₀ : ⁅exchangeE 0, w⁆ = 0) (hwE₁ : ⁅exchangeE 1, w⁆ = 0) :
    ∃ j : M →ₗ⁅ℂ,exchangeLie⁆ N, Function.Injective j ∧ j v = w := by
  let originalRingM : LieRingModule exchangeLie M := inferInstance
  let originalModuleM : LieModule ℂ exchangeLie M := inferInstance
  let originalRingN : LieRingModule exchangeLie N := inferInstance
  let originalModuleN : LieModule ℂ exchangeLie N := inferInstance
  let aM := LieModule.toEnd ℂ exchangeLie M
  let aN := LieModule.toEnd ℂ exchangeLie N
  let fM := aM.comp exchangePlaneSwapLieEquiv.toLieHom
  let fN := aN.comp exchangePlaneSwapLieEquiv.toLieHom
  have hv' := exchangeHighest_isHighestWeightVector A B v hv hvH hvE₀ hvE₁
  have hw' := exchangeHighest_isHighestWeightVector A B w hw hwH hwE₀ hwE₁
  have hi := lieIrreducible_pullback_equiv (M := M) exchangePlaneSwapLieEquiv
  have hS := exchangeHighest_ordered_lieSpan_irreducible A B w hw hwH hwE₀ hwE₁
  letI : LieRingModule exchangeLie M := LieRingModule.compLieHom M fM
  letI : LieModule ℂ exchangeLie M := LieModule.compLieHom M fM
  letI : LieRingModule exchangeLie N := LieRingModule.compLieHom N fN
  letI : LieModule ℂ exchangeLie N := LieModule.compLieHom N fN
  letI : LieModule.IsIrreducible ℂ exchangeLie M := hi
  let S := LieSubmodule.lieSpan ℂ exchangeLie {w}
  let wS : S := ⟨w, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  letI : LieModule.IsIrreducible ℂ exchangeLie S := hS
  have hwS : IsHighestWeightVector (minusculeCartan (I := Fin 2))
      (minusculePositiveAlgebra 1) (minusculeRowWeight ![A, B]) wS :=
    highestWeightVector_of_injective_lieHom _ _ _ S.incl
      (fun x y h ↦ Subtype.ext h) wS hw'
  obtain ⟨base, s, H, hcoord, hbase, hreg, hpos⟩ := exists_minusculePositiveAlgebra 1
  have hvRoot : IsHighestWeightVector (minusculeCartan (I := Fin 2))
      (positiveRootSubalgebra (minusculeCartan (I := Fin 2)) H)
      (minusculeRowWeight ![A, B]) v := hpos ▸ hv'
  have hwRoot : IsHighestWeightVector (minusculeCartan (I := Fin 2))
      (positiveRootSubalgebra (minusculeCartan (I := Fin 2)) H)
      (minusculeRowWeight ![A, B]) wS := hpos ▸ hwS
  obtain ⟨e, he⟩ := exists_lieModuleEquiv_of_same_root_highestWeight
    (minusculeCartan (I := Fin 2)) H hreg (minusculeRowWeight ![A, B]) v wS hvRoot hwRoot
  let j₀ : M →ₗ⁅ℂ,exchangeLie⁆ N := S.incl.comp e.toLieModuleHom
  have hj : Function.Injective j₀ := by
    intro x y h
    exact e.injective (Subtype.ext h)
  have hjv : j₀ v = w := congrArg Subtype.val he
  let J : M →ₗ[ℂ] N := j₀.toLinearMap
  have hJinj : Function.Injective J := hj
  have hJv : J v = w := hjv
  have hOriginal (X : exchangeLie) (u : M) : J (aM X u) = aN X (J u) := by
    have h := j₀.map_lie (exchangePlaneSwapLieEquiv.symm X) u
    change j₀ (aM (exchangePlaneSwapLieEquiv (exchangePlaneSwapLieEquiv.symm X)) u) =
      aN (exchangePlaneSwapLieEquiv (exchangePlaneSwapLieEquiv.symm X)) (j₀ u) at h
    simpa only [J, LieModuleHom.coe_toLinearMap, LieEquiv.apply_symm_apply] using h
  letI : LieRingModule exchangeLie M := originalRingM
  letI : LieModule ℂ exchangeLie M := originalModuleM
  letI : LieRingModule exchangeLie N := originalRingN
  letI : LieModule ℂ exchangeLie N := originalModuleN
  exact ⟨{ toLinearMap := J, map_lie' := fun {X u} ↦ hOriginal X u }, hJinj, hJv⟩

end ClassicalFPP.SectionFive
