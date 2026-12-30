import ClassicalFPP.SectionFiveMinusculeExponents
import ClassicalFPP.SectionFiveMinusculeLowestQuotient
import ClassicalFPP.SectionFiveMinusculeTensor
import ClassicalFPP.SectionFiveVermaDual
import ClassicalFPP.SectionFiveVermaIrreducible

/-! The original positive-root quotient and the dual of the finite Verma quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "U" => UniversalEnvelopingAlgebra ℂ P
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private local instance : Module.Finite ℂ 𝔤 := inferInstance
private local instance : LieModule.IsTriangularizable ℂ 𝔥 𝔤 := inferInstance

theorem nonempty_minuscule_linear_presentation
    (μ : Weight (n + 1)) (hμ : Antitone μ)
      (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
      (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
      (H : 𝔥) (hreg : ∀ α : (𝔥).root, (α.1 H).re ≠ 0)
      (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
      (hpos : P = positiveRootSubalgebra 𝔥 H)
      (m : base.support → ℕ)
      (hm : ∀ i, minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m i : ℂ))
      (hb : 𝔥 ≤ nonnegativeRootSubalgebra 𝔥 H)
      (hp : positiveRootSubalgebra 𝔥 H ≤ nonnegativeRootSubalgebra 𝔥 H)
      (d : nonnegativeRootSubalgebra 𝔥 H →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
      (hd : ∀ Y : 𝔥, d ((𝔥).inclusion hb Y) 1 = minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y)
      (hdp : ∀ X : positiveRootSubalgebra 𝔥 H,
        d ((positiveRootSubalgebra 𝔥 H).inclusion hp X) 1 = 0)
      (F : base.support → positiveRootSubalgebra 𝔥 (-H))
      (hF : ∀ i, F i ≠ 0 ∧ (F i : 𝔤) ∈ rootSpace 𝔥 (-(i.val.val : 𝔥 → ℂ))) :
    let W : Submodule (UniversalEnvelopingAlgebra ℂ 𝔤)
        (compactLieInducedModule (nonnegativeRootSubalgebra 𝔥 H) d) :=
      Submodule.span (UniversalEnvelopingAlgebra ℂ 𝔤)
        (Set.range fun i : base.support ↦
          (ι (F i : 𝔤) : UniversalEnvelopingAlgebra ℂ 𝔤) ^ (m i + 1) •
            compactLieInducedGenerator (nonnegativeRootSubalgebra 𝔥 H) d (1 : ℂ))
    Nonempty ((U ⧸ minusculePositiveRelations n μ) ≃ₗ[ℂ]
      (compactLieInducedModule (nonnegativeRootSubalgebra 𝔥 H) d ⧸ W)) := by
  intro W
  have hC := exists_opposite_row_quotient_equiv (n := n) μ hμ base s hcoord H hpos F hF m hm
  obtain ⟨e, _, qpos, _, _⟩ := hC
  have hB := exists_verma_root_power_quotient_equiv (g := 𝔤) 𝔥 H hreg base hbase
    (minusculeRowWeight (fun j ↦ (μ j : ℂ))) m hm
    hb hp d hd hdp F (fun i ↦ (hF i).2)
  obtain ⟨E, _, qneg, _, _⟩ := hB
  exact ⟨qpos.symm.trans qneg⟩

theorem exists_minuscule_dual_presentation
    (μ : Weight (n + 1)) (hμ : Antitone μ)
      (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
      (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
      (H : 𝔥) (hreg : ∀ α : (𝔥).root, (α.1 H).re ≠ 0)
      (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
      (hpos : P = positiveRootSubalgebra 𝔥 H)
      (m : base.support → ℕ)
      (hm : ∀ i, minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m i : ℂ))
      (hb : 𝔥 ≤ nonnegativeRootSubalgebra 𝔥 H)
      (hp : positiveRootSubalgebra 𝔥 H ≤ nonnegativeRootSubalgebra 𝔥 H)
      (d : nonnegativeRootSubalgebra 𝔥 H →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
      (hd : ∀ Y : 𝔥, d ((𝔥).inclusion hb Y) 1 = minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y)
      (hdp : ∀ X : positiveRootSubalgebra 𝔥 H,
        d ((positiveRootSubalgebra 𝔥 H).inclusion hp X) 1 = 0)
      (F : base.support → positiveRootSubalgebra 𝔥 (-H))
      (hF : ∀ i, F i ≠ 0 ∧ (F i : 𝔤) ∈ rootSpace 𝔥 (-(i.val.val : 𝔥 → ℂ))) :
    let χ := minusculeRowWeight (fun j ↦ (μ j : ℂ))
    let b := nonnegativeRootSubalgebra 𝔥 H
    let v₀ := compactLieInducedGenerator b d (1 : ℂ)
    let W : Submodule (UniversalEnvelopingAlgebra ℂ 𝔤) (compactLieInducedModule b d) :=
      Submodule.span (UniversalEnvelopingAlgebra ℂ 𝔤)
        (Set.range fun i : base.support ↦
          (ι (F i : 𝔤) : UniversalEnvelopingAlgebra ℂ 𝔤) ^ (m i + 1) • v₀)
    let V := compactLieInducedModule b d ⧸ W
    Module.Finite ℂ V → W.mkQ v₀ ≠ 0 →
    letI := asLieRingModule ℂ 𝔤 V
    letI := asLieModule ℂ 𝔤 V
    letI : Module U (Module.Dual ℂ V) := asModule ℂ P (Module.Dual ℂ V)
    letI := isScalarTower_asModule ℂ P (Module.Dual ℂ V)
    ∃ l : Module.Dual ℂ V, l (W.mkQ v₀) = 1 ∧
      (∀ Y : 𝔥, ⁅(Y : 𝔤), l⁆ = -(χ Y) • l) ∧
      (∀ X : positiveRootSubalgebra 𝔥 (-H), ⁅(X : 𝔤), l⁆ = 0) ∧
      ∃ e : (U ⧸ minusculePositiveRelations n μ) ≃ₗ[U] Module.Dual ℂ V,
        e ((minusculePositiveRelations n μ).mkQ 1) = l := by
  intro χ b v₀ W V hfin hv
  letI : Module.Finite ℂ V := hfin
  letI := asLieRingModule ℂ 𝔤 V
  letI := asLieModule ℂ 𝔤 V
  letI : Module U (Module.Dual ℂ V) := asModule ℂ P (Module.Dual ℂ V)
  letI := isScalarTower_asModule ℂ P (Module.Dual ℂ V)
  have hc : IsCompl (positiveRootSubalgebra 𝔥 (-H)).toSubmodule b.toSubmodule := by
    simpa only [neg_neg] using isCompl_positive_nonpositive_rootSubalgebra 𝔥 (-H)
  have hs : IsSimpleModule (UniversalEnvelopingAlgebra ℂ 𝔤) V :=
    isSimpleModule_finite_symplectic_verma_quotient (n := n) base s hcoord H hreg hbase
      μ hμ hb hp d hd hdp W hfin hv
  have hw := induced_simpleRoot_power_borel_stable (g := 𝔤) 𝔥 H hreg base hbase χ m hm
    b hb hp d hd hdp (fun i ↦ (F i : 𝔤)) (fun i ↦ (hF i).2)
  have hL := exists_verma_dual_positive_generator (g := 𝔤) 𝔥 b hb H hreg hc d χ hd F m hw
  have hL' := hL hfin hs
  obtain ⟨l, hl, hH, hN, hgen⟩ := hL'
  have hne : l ≠ 0 := fun hz ↦ zero_ne_one (by simpa only [hz, LinearMap.zero_apply] using hl)
  have hlow (Y : 𝔥) : ⁅(Y : 𝔤), l⁆ = -(χ Y) • l := by
    apply LinearMap.ext
    intro x
    change -l (ι (Y : 𝔤) • x) = -(χ Y) • l x
    exact (congrArg Neg.neg (hH Y x)).trans (neg_smul (χ Y) (l x)).symm
  have hneg (X : positiveRootSubalgebra 𝔥 (-H)) : ⁅(X : 𝔤), l⁆ = 0 := by
    apply LinearMap.ext
    intro x
    change -l (ι (X : 𝔤) • x) = 0
    exact (congrArg Neg.neg (hN X x)).trans neg_zero
  have hgenP : LieSubmodule.lieSpan ℂ P {l} = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    exact (congrArg (fun q : LieSubalgebra ℂ 𝔤 ↦
      (LieSubmodule.lieSpan ℂ q {l}).toSubmodule) hpos).trans
        (congrArg LieSubmodule.toSubmodule hgen)
  have hmap := exists_minuscule_lowest_quotient_map (n := n) (V := Module.Dual ℂ V)
    (fun X x ↦ asModule_ι_smul ℂ P (Module.Dual ℂ V) X x)
    μ hμ base s hcoord H hbase l hne hlow hneg hgenP
  obtain ⟨f, hf, hsurj⟩ := hmap
  have hE : Nonempty ((U ⧸ minusculePositiveRelations n μ) ≃ₗ[ℂ] V) :=
    nonempty_minuscule_linear_presentation (n := n) (μ := μ) (hμ := hμ)
      (base := base) (s := s) (hcoord := hcoord) (H := H) (hreg := hreg)
      (hbase := hbase) (hpos := hpos) (m := m) (hm := hm) (hb := hb) (hp := hp)
      (d := d) (hd := hd) (hdp := hdp) (F := F) (hF := hF)
  obtain ⟨E⟩ := hE
  have hEquiv := equiv_dual_of_surjective (k := ℂ) (A := U)
    (Q := U ⧸ minusculePositiveRelations n μ) (V := V) E f hsurj
  obtain ⟨e, he⟩ := hEquiv
  exact ⟨l, hl, hlow, hneg, e, (he _).trans hf⟩

theorem exists_minuscule_verma_tensor_highest
    (μ : Weight (n + 1)) (hμ : Antitone μ)
      (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
      (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
      (H : 𝔥) (hreg : ∀ α : (𝔥).root, (α.1 H).re ≠ 0)
      (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
      (hpos : P = positiveRootSubalgebra 𝔥 H)
      (m : base.support → ℕ)
      (hm : ∀ i, minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m i : ℂ))
      (hb : 𝔥 ≤ nonnegativeRootSubalgebra 𝔥 H)
      (hp : positiveRootSubalgebra 𝔥 H ≤ nonnegativeRootSubalgebra 𝔥 H)
      (d : nonnegativeRootSubalgebra 𝔥 H →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
      (hd : ∀ Y : 𝔥, d ((𝔥).inclusion hb Y) 1 = minusculeRowWeight (fun j ↦ (μ j : ℂ)) Y)
      (hdp : ∀ X : positiveRootSubalgebra 𝔥 H,
        d ((positiveRootSubalgebra 𝔥 H).inclusion hp X) 1 = 0)
      (F : base.support → positiveRootSubalgebra 𝔥 (-H))
      (hF : ∀ i, F i ≠ 0 ∧ (F i : 𝔤) ∈ rootSpace 𝔥 (-(i.val.val : 𝔥 → ℂ))) :
    let χ := minusculeRowWeight (fun j ↦ (μ j : ℂ))
    let b := nonnegativeRootSubalgebra 𝔥 H
    let v₀ := compactLieInducedGenerator b d (1 : ℂ)
    let W : Submodule (UniversalEnvelopingAlgebra ℂ 𝔤) (compactLieInducedModule b d) :=
      Submodule.span (UniversalEnvelopingAlgebra ℂ 𝔤)
        (Set.range fun i : base.support ↦
          (ι (F i : 𝔤) : UniversalEnvelopingAlgebra ℂ 𝔤) ^ (m i + 1) • v₀)
    let V := compactLieInducedModule b d ⧸ W
    Module.Finite ℂ V → W.mkQ v₀ ≠ 0 →
    letI := asLieRingModule ℂ 𝔤 V
    letI := asLieModule ℂ 𝔤 V
    letI : LieRingModule 𝔤 (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) :=
      LieRingModule.compLieHom _ minusculeDefiningLieHom
    letI : LieModule ℂ 𝔤 (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) :=
      LieModule.compLieHom _ minusculeDefiningLieHom
    ∀ σ : Fin (n + 1) ⊕ Fin (n + 1),
      Antitone (minusculeShift μ σ) ∧ (∀ j, 0 ≤ minusculeShift μ σ j) →
      ∃ t : V ⊗[ℂ] (Fin (n + 1) ⊕ Fin (n + 1) → ℂ),
        IsHighestWeightVector 𝔥 P (χ + minusculeSignedWeight σ) t := by
  intro χ b v₀ W V hfin hv
  letI : Module.Finite ℂ V := hfin
  letI := asLieRingModule ℂ 𝔤 V
  letI := asLieModule ℂ 𝔤 V
  letI : LieRingModule 𝔤 (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) :=
    LieRingModule.compLieHom _ minusculeDefiningLieHom
  letI : LieModule ℂ 𝔤 (Fin (n + 1) ⊕ Fin (n + 1) → ℂ) :=
    LieModule.compLieHom _ minusculeDefiningLieHom
  letI : Module U (Module.Dual ℂ V) := asModule ℂ P (Module.Dual ℂ V)
  letI := isScalarTower_asModule ℂ P (Module.Dual ℂ V)
  have hD := exists_minuscule_dual_presentation (n := n) (μ := μ) (hμ := hμ)
    (base := base) (s := s) (hcoord := hcoord) (H := H) (hreg := hreg)
    (hbase := hbase) (hpos := hpos) (m := m) (hm := hm) (hb := hb) (hp := hp)
    (d := d) (hd := hd) (hdp := hdp) (F := F) (hF := hF)
  have hD' := hD hfin hv
  obtain ⟨l, _, hH, _, e, he⟩ := hD'
  intro σ hshift
  exact exists_minuscule_tensor_highest_of_dual_presentation (n := n) (M := V)
    (fun X φ ↦ asModule_ι_smul ℂ P (Module.Dual ℂ V) X φ)
    μ hμ l e he hH σ hshift

end ClassicalFPP.SectionFive
