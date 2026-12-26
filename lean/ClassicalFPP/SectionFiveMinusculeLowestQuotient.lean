import ClassicalFPP.SectionFiveLowestRootPowers
import ClassicalFPP.SectionFiveMinusculeExponents
import ClassicalFPP.SectionFiveMinusculeVerma

/-! The original positive-root quotient maps onto every finite cyclic lowest module. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "U" => UniversalEnvelopingAlgebra ℂ P

set_option maxHeartbeats 400000 in
theorem exists_minuscule_lowest_quotient_map
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
    [Module.Finite ℂ V] [Module U V] [IsScalarTower ℂ U V]
    (hcompat : ∀ (X : P) (x : V), UniversalEnvelopingAlgebra.ι ℂ X • x = ⁅(X : 𝔤), x⁆)
    (μ : Weight (n + 1)) (hμ : Antitone μ)
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (H : 𝔥) (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
    (v : V) (hv : v ≠ 0)
    (hHv : ∀ Y : 𝔥, ⁅(Y : 𝔤), v⁆ = -(minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y) • v)
    (hNv : ∀ X : positiveRootSubalgebra 𝔥 (-H), ⁅(X : 𝔤), v⁆ = 0)
    (hgen : LieSubmodule.lieSpan ℂ P {v} = ⊤) :
    ∃ f : (U ⧸ minusculePositiveRelations n μ) →ₗ[U] V,
      f ((minusculePositiveRelations n μ).mkQ 1) = v ∧ Function.Surjective f := by
  classical
  choose m hm using minusculeRowWeight_dominant μ hμ base s hcoord
  let L : U →ₗ[U] V := LinearMap.toSpanSingleton U V v
  have haction (X : P) (k : ℕ) :
      (UniversalEnvelopingAlgebra.ι ℂ X) ^ k • v = (LieModule.toEnd ℂ 𝔤 V (X : 𝔤) ^ k) v := by
    induction k with
    | zero => simp only [pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      simp only [pow_succ', mul_smul, hcompat, ih, Module.End.mul_apply, LieModule.toEnd_apply_apply]
  have hzero (i : base.support) : L ((UniversalEnvelopingAlgebra.ι ℂ
      (⟨minusculeIndexedRoot n (s i), minusculeIndexedRoot_mem n (s i)⟩ : P)) ^ (m i + 1)) = 0 := by
    change (UniversalEnvelopingAlgebra.ι ℂ
      (⟨minusculeIndexedRoot n (s i), minusculeIndexedRoot_mem n (s i)⟩ : P)) ^ (m i + 1) • v = 0
    rw [haction]
    have hi : (minusculeSimpleWeight (s i) : 𝔥 → ℂ) = i.val.val :=
      funext fun Y ↦ (LinearMap.congr_fun (hcoord i) Y).symm
    have hroot : minusculeIndexedRoot n (s i) ∈ rootSpace 𝔥 (i.val.val : 𝔥 → ℂ) :=
      Eq.mp (congrArg (fun α : 𝔥 → ℂ ↦ minusculeIndexedRoot n (s i) ∈ rootSpace 𝔥 α) hi)
        (minusculeIndexedRoot_weight n (s i))
    have hz := lowest_root_power_zero (g := 𝔤) (V := V) 𝔥 H
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v hv hHv hNv i.val
      ((hbase i.val).mp (base.isPos_of_mem_support i.property)) (m i) (hm i)
      (minusculeIndexedRoot n (s i)) hroot
    simpa only using hz
  have hK := minuscule_indexed_relations μ hμ base s hcoord m hm
  have hJ : minusculePositiveRelations n μ ≤ L.ker := hK.symm.le.trans
    (Submodule.span_le.mpr (Set.forall_mem_range.mpr hzero))
  have hspan : Submodule.span U {v} = ⊤ := by
    rw [← lieSubmoduleOrderIso_lieSpan hcompat, hgen, map_top]
  exact exists_cyclic_quotient_surjection (Set.range (minusculePositiveRelation n μ)) v
    (fun a ha ↦ hJ (Submodule.subset_span ha)) hspan

end ClassicalFPP.SectionFive
