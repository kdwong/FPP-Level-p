import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaEvaluation
import ClassicalFPP.SectionFiveVermaRootRelations
import ClassicalFPP.SectionFiveLowestRootPowers

/-! The highest coefficient descends to the simple-root-power quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem enveloping_map_preserves_ker
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    (p : LieSubalgebra ℂ g) (l : V →ₗ[ℂ] ℂ)
    (hl : ∀ (X : p) (v : V), l (ι (X : g) • v) = 0)
    (u : UniversalEnvelopingAlgebra ℂ p) (v : V) (hv : l v = 0) :
    l (TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u • v) = 0 := by
  induction u using induction_ι generalizing v with
  | «ι» X => simpa only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl] using hl X v
  | algebraMap c => rw [AlgHom.commutes, algebraMap_smul, l.map_smul, hv, smul_zero]
  | add a b ha hb => rw [map_add, add_smul, l.map_add, ha v hv, hb v hv, add_zero]
  | mul a b ha hb => rw [map_mul, mul_smul]; exact ha _ (hb v hv)

theorem borel_span_le_ker [Module.Finite ℂ g]
    {V S : Type*} [AddCommGroup V] [Module ℂ V] [Module U V]
    [IsScalarTower ℂ U V] [SMulCommClass U ℂ V]
    (b p : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule b.toSubmodule)
    (w : S → V) (hw : ∀ s (X : b), ∃ c : ℂ, ι (X : g) • w s = c • w s)
    (l : V →ₗ[ℂ] ℂ) (hl : ∀ (X : p) (v : V), l (ι (X : g) • v) = 0)
    (hzero : ∀ s, l (w s) = 0) :
    (Submodule.span U (Set.range w)).restrictScalars ℂ ≤ l.ker := by
  rw [span_borel_lines_eq_complement_span b p hc w hw]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, u, rfl⟩
  exact enveloping_map_preserves_ker p l hl u (w s) (hzero s)

theorem exists_verma_quotient_lowest_coefficient [Module.Finite ℂ g] [IsKilling ℂ g]
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    {S : Type*} (F : S → positiveRootSubalgebra h (-H)) (m : S → ℕ)
    (hw : ∀ s (X : b), ∃ c : ℂ,
      ι (X : g) • ((ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1) =
        c • ((ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1)) :
    let v := compactLieInducedGenerator b d 1
    let N := Submodule.span U (Set.range fun s ↦ (ι (F s : g)) ^ (m s + 1) • v)
    ∃ l : (compactLieInducedModule b d ⧸ N) →ₗ[ℂ] ℂ,
      l (N.mkQ v) = 1 ∧
      (∀ (Y : h) (x : compactLieInducedModule b d ⧸ N), l (ι (Y : g) • x) = χ Y • l x) ∧
      ∀ (X : positiveRootSubalgebra h (-H)) (x : compactLieInducedModule b d ⧸ N),
        l (ι (X : g) • x) = 0 := by
  intro v N
  obtain ⟨l, hv, hcartan, hneg⟩ := exists_verma_highest_coefficient h b hb H hc d χ hd
  have hzero (s : S) : l ((ι (F s : g)) ^ (m s + 1) • v) = 0 := by
    rw [pow_succ', mul_smul]
    exact hneg (F s) _
  have hN : N.restrictScalars ℂ ≤ l.ker := borel_span_le_ker b _ hc _ hw l hneg hzero
  let lq : (compactLieInducedModule b d ⧸ N) →ₗ[ℂ] ℂ := (N.restrictScalars ℂ).liftQ l hN
  have hq (x) : lq (N.mkQ x) = l x := rfl
  refine ⟨lq, (hq v).trans hv, ?_, ?_⟩
  · intro Y x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rw [← N.mkQ.map_smul, hq, hq]
    exact hcartan Y x
  · intro X x
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rw [← N.mkQ.map_smul, hq]
    exact hneg X x

theorem exists_verma_dual_positive_generator [Module.Finite ℂ g] [IsKilling ℂ g]
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    {S : Type*} (F : S → positiveRootSubalgebra h (-H)) (m : S → ℕ)
    (hw : ∀ s (X : b), ∃ c : ℂ,
      ι (X : g) • ((ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1) =
        c • ((ι (F s : g)) ^ (m s + 1) • compactLieInducedGenerator b d 1)) :
    let v := compactLieInducedGenerator b d 1
    let N := Submodule.span U (Set.range fun s ↦ (ι (F s : g)) ^ (m s + 1) • v)
    let V := compactLieInducedModule b d ⧸ N
    Module.Finite ℂ V → IsSimpleModule U V →
    letI := asLieRingModule ℂ g V
    letI := asLieModule ℂ g V
    ∃ l : Module.Dual ℂ V, l (N.mkQ v) = 1 ∧
      (∀ (Y : h) (x : V), l (ι (Y : g) • x) = χ Y • l x) ∧
      (∀ (X : positiveRootSubalgebra h (-H)) (x : V), l (ι (X : g) • x) = 0) ∧
      LieSubmodule.lieSpan ℂ (positiveRootSubalgebra h H) {l} = ⊤ := by
  intro v N V hfin hsimple
  letI : Module.Finite ℂ V := hfin
  letI : IsSimpleModule U V := hsimple
  letI := asLieRingModule ℂ g V
  letI := asLieModule ℂ g V
  haveI : LieModule.IsIrreducible ℂ g V :=
    (lieSubmoduleOrderIso (R := ℂ) (L := g) (M := V) (fun _ _ ↦ rfl)).isSimpleOrder
  obtain ⟨l, hl, hH, hN⟩ := exists_verma_quotient_lowest_coefficient h b hb H hc d χ hd F m hw
  have hne : l ≠ 0 := fun hz ↦ zero_ne_one (by simpa only [hz, LinearMap.zero_apply] using hl)
  exact ⟨l, hl, hH, hN, coefficient_dual_positive_cyclic h H hreg χ l hne hH hN⟩

end ClassicalFPP.SectionFive
