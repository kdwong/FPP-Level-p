import ClassicalFPP.SectionFiveVermaIrreducible
import ClassicalFPP.SectionFiveMinusculeVerma

/-! A highest vector in a finite symplectic module generates an irreducible submodule. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

local instance : Module.Finite ℂ 𝔤 := inferInstance
local instance : LieModule.IsTriangularizable ℂ 𝔥 𝔤 := inferInstance

theorem isIrreducible_of_cyclic_symplectic_highest
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]
    (χ : Module.Dual ℂ 𝔥) (v : M) (hv : IsHighestWeightVector 𝔥 P χ v)
    (hgen : LieSubmodule.lieSpan ℂ 𝔤 {v} = ⊤) : LieModule.IsIrreducible ℂ 𝔤 M := by
  obtain ⟨base, s, H, hcoord, hbase, hreg, hpos⟩ := exists_minusculePositiveAlgebra n
  have hv' : IsHighestWeightVector 𝔥 (positiveRootSubalgebra 𝔥 H) χ v := hpos ▸ hv
  obtain ⟨μ, hμ, rfl⟩ := highest_weight_is_dominant_row base s hcoord H
    (fun i ↦ (hbase i.val).mp (base.isPos_of_mem_support i.property)) χ v hv'
  let χ := minusculeRowWeight (fun j ↦ (μ j : ℂ))
  obtain ⟨hc, hb, hp, d, hd, hdp⟩ := exists_nonnegativeRootSubalgebra_inducing_action 𝔥 H hreg χ
  let b := nonnegativeRootSubalgebra 𝔥 H
  letI : Module U M := asModule ℂ 𝔤 M
  letI := isScalarTower_asModule ℂ 𝔤 M
  have hr (a : Module.Dual ℂ 𝔥) (ha : rootSpace 𝔥 (a : 𝔥 → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let α : LieModule.Weight ℂ 𝔥 𝔤 := ⟨a, ha⟩
    have hn : α.IsNonZero := fun hh ↦ hz (DFunLike.coe_injective hh)
    exact hreg ⟨α, by simpa [LieSubalgebra.root] using hn⟩ he
  have hsum : b.toSubmodule = (𝔥).toSubmodule ⊔ (positiveRootSubalgebra 𝔥 H).toSubmodule :=
    nonnegative_rootSubalgebra_eq_cartan_sup_positive 𝔥 H hr
  have hB (X : b) : ⁅(X : 𝔤), v⁆ = d X 1 • v := by
    have hX : (X : 𝔤) ∈ (𝔥).toSubmodule ⊔ (positiveRootSubalgebra 𝔥 H).toSubmodule :=
      hsum ▸ X.property
    obtain ⟨Y, hY, Z, hZ, he⟩ := Submodule.mem_sup.mp hX
    have hx : X = (𝔥).inclusion hb ⟨Y, hY⟩ +
        (positiveRootSubalgebra 𝔥 H).inclusion hp ⟨Z, hZ⟩ := Subtype.ext he.symm
    have hy : ⁅Y, v⁆ = χ ⟨Y, hY⟩ • v :=
      (LieModule.mem_weightSpace _ _).mp hv'.2.1 ⟨Y, hY⟩
    calc
      ⁅(X : 𝔤), v⁆ = χ ⟨Y, hY⟩ • v := by
        rw [← he, add_lie, hy, hv'.2.2 Z hZ, add_zero]
      _ = d X 1 • v := by
        rw [hx, map_add, LinearMap.add_apply, hd, hdp, add_zero, smul_eq_mul, mul_one]
  let f : ℂ →ₗ[ℂ] M := LinearMap.toSpanSingleton ℂ M v
  have hf (X : b) (c : ℂ) : f (d X c) = ι (X : 𝔤) • f c := by
    have hdX : d X c = c • d X 1 := by simpa using (d X).map_smul c (1 : ℂ)
    change d X c • v = ι (X : 𝔤) • (c • v)
    rw [hdX, asModule_ι_smul, lie_smul, hB, smul_smul, smul_eq_mul]
  obtain ⟨F, hF, _⟩ := existsUnique_compactLieInduced_lift b d f hf
  have hspan : Submodule.span U {v} = ⊤ := by
    rw [← lieSubmoduleOrderIso_lieSpan (asModule_ι_smul ℂ 𝔤 M), hgen, map_top]
  have hfspan : Submodule.span U (Set.range f) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_mono
    exact Set.singleton_subset_iff.mpr ⟨1, by simp [f]⟩
  have hsurj : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hfspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact ⟨compactLieInducedGenerator b d c, hF c⟩
  let e := F.quotKerEquivOfSurjective hsurj
  have he : e (F.ker.mkQ (compactLieInducedGenerator b d 1)) = v := by
    exact (F.quotKerEquivOfSurjective_apply_mk hsurj _).trans (by simpa [f] using hF 1)
  letI : Module.Finite ℂ (compactLieInducedModule b d ⧸ F.ker) :=
    Module.Finite.of_injective (e.restrictScalars ℂ).toLinearMap e.injective
  have hne : F.ker.mkQ (compactLieInducedGenerator b d 1) ≠ 0 := by
    intro hz
    exact hv.1 (he.symm.trans (by rw [hz, map_zero]))
  letI : IsSimpleModule U (compactLieInducedModule b d ⧸ F.ker) :=
    isSimpleModule_finite_symplectic_verma_quotient (n := n) base s hcoord H hreg hbase
      μ hμ hb hp d (fun Y ↦ by simpa using hd Y 1) (fun X ↦ hdp X 1) F.ker inferInstance hne
  letI : IsSimpleModule U M := IsSimpleModule.congr e.symm
  exact (lieSubmoduleOrderIso (asModule_ι_smul ℂ 𝔤 M)).isSimpleOrder

theorem isIrreducible_lieSpan_symplectic_highest
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule 𝔤 M] [LieModule ℂ 𝔤 M]
    (χ : Module.Dual ℂ 𝔥) (v : M) (hv : IsHighestWeightVector 𝔥 P χ v) :
    LieModule.IsIrreducible ℂ 𝔤 (LieSubmodule.lieSpan ℂ 𝔤 {v}) := by
  let S := LieSubmodule.lieSpan ℂ 𝔤 {v}
  let w : S := ⟨v, LieSubmodule.subset_lieSpan rfl⟩
  have hw : IsHighestWeightVector 𝔥 P χ w := by
    refine ⟨fun hz ↦ hv.1 (congrArg Subtype.val hz),
      (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      exact Subtype.ext ((LieModule.mem_weightSpace _ _).mp hv.2.1 Y)
    · intro X hX
      exact Subtype.ext (hv.2.2 X hX)
  exact isIrreducible_of_cyclic_symplectic_highest χ w hw
    (TauCeti.lieSpan_singleton_eq_top_of_lieSpan_eq rfl)

end ClassicalFPP.SectionFive
