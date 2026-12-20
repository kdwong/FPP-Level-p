import ClassicalFPP.SectionFiveVermaHighestLine
import ClassicalFPP.SectionFiveVermaCentralCharacter
import ClassicalFPP.SectionFiveHighestDominance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveRootHighestWeight
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-! A cyclic finite highest-weight module with one highest-weight line is irreducible. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {g : Type u} [LieRing g] [LieAlgebra ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem enveloping_highest_weight_coroot_nat
    [Module.Finite ℂ g] [IsKilling ℂ g]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    [SMulCommClass U ℂ V] [Module.Finite ℂ V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (ψ : Module.Dual ℂ h)
    (x : V) (hx : x ≠ 0) (hxc : ∀ Y : h, ι (Y : g) • x = ψ Y • x)
    (hxp : ∀ X : positiveRootSubalgebra h H, ι (X : g) • x = 0)
    (α : h.root) (hα : 0 < (α.1 H).re) :
    ∃ m : ℕ, ψ (IsKilling.coroot α.1) = (m : ℂ) := by
  let : LieRingModule g V := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ g V
  let : LieModule ℂ g V := TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ g V
  exact highest_weight_coroot_nat h H ψ x
    ⟨hx, (LieModule.mem_weightSpace _ _).mpr hxc, fun X hX ↦ hxp ⟨X, hX⟩⟩ α hα

theorem verma_quotient_generator_action (b : LieSubalgebra ℂ g)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (N : Submodule U (compactLieInducedModule b d)) (X : b) :
    ι (X : g) • N.mkQ (compactLieInducedGenerator b d 1) =
      d X 1 • N.mkQ (compactLieInducedGenerator b d 1) := by
  let G : ℂ →ₗ[ℂ] (compactLieInducedModule b d ⧸ N) :=
    (N.mkQ.restrictScalars ℂ).comp (compactLieInducedGenerator b d)
  have he := congrArg N.mkQ (compactLieInducedGenerator_intertwines b d X 1)
  change N.mkQ (ι (X : g) • compactLieInducedGenerator b d 1) = G (d X 1) at he
  rw [N.mkQ.map_smul] at he
  change ι (X : g) • G 1 = d X 1 • G 1
  exact he.trans (by simpa only [smul_eq_mul, mul_one] using G.map_smul (d X 1) (1 : ℂ))

theorem verma_quotient_generator_span (b : LieSubalgebra ℂ g)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (N : Submodule U (compactLieInducedModule b d)) :
    Submodule.span U {N.mkQ (compactLieInducedGenerator b d 1)} = ⊤ := by
  let S := Submodule.span U {compactLieInducedGenerator b d 1}
  have hgen (c : ℂ) : compactLieInducedGenerator b d c = c • compactLieInducedGenerator b d 1 := by
    simpa only [smul_eq_mul, mul_one] using (compactLieInducedGenerator b d).map_smul c (1 : ℂ)
  have hS : S = ⊤ := top_unique (by
    rw [← compactLieInducedGenerator_span b d]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    rw [hgen]
    exact (S.restrictScalars ℂ).smul_mem c (Submodule.subset_span (Set.mem_singleton _)))
  have he : S.map N.mkQ = Submodule.span U {N.mkQ (compactLieInducedGenerator b d 1)} := by
    change (Submodule.span U {compactLieInducedGenerator b d 1}).map N.mkQ = _
    rw [Submodule.map_span, Set.image_singleton]
  rw [hS, Submodule.map_top] at he
  exact he.symm.trans (LinearMap.range_eq_top.mpr N.mkQ_surjective)

theorem isSimpleModule_of_cyclic_highest_line
    [Module.Finite ℂ g] [IsKilling ℂ g]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    [SMulCommClass U ℂ V] [Module.Finite ℂ V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (χ : Module.Dual ℂ h)
    (v : V) (hv : v ≠ 0) (hspan : Submodule.span U {v} = ⊤)
    (hline : ∀ x : V, ι (H : g) • x = χ H • x → ∃ c : ℂ, x = c • v)
    (hhighest : ∀ (ψ : Module.Dual ℂ h) (x : V), x ≠ 0 →
      (∀ Y : h, ι (Y : g) • x = ψ Y • x) →
      (∀ X : positiveRootSubalgebra h H, ι (X : g) • x = 0) → ψ = χ) :
    IsSimpleModule U V := by
  classical
  let : Nontrivial V := nontrivial_of_ne v 0 hv
  apply (isSimpleModule_iff U V).mpr
  refine ⟨fun S ↦ or_iff_not_imp_left.mpr fun hS ↦ ?_⟩
  let : Nontrivial S := S.nontrivial_iff_ne_bot.mpr hS
  let : Module.Finite ℂ S := Module.Finite.of_injective (S.subtype.restrictScalars ℂ) Subtype.val_injective
  let : LieRingModule g S := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ g S
  let : LieModule ℂ g S := TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ g S
  obtain ⟨ψ, u, hu⟩ := exists_highestWeightVector_positiveRootSubalgebra (V := S) h H
  have hune : (u : V) ≠ 0 := fun hz ↦ hu.1 (Subtype.ext hz)
  have huc (Y : h) : ι (Y : g) • (u : V) = ψ Y • (u : V) :=
    congrArg (fun x : S ↦ (x : V)) ((LieModule.mem_weightSpace _ _).mp hu.2.1 Y)
  have hup (X : positiveRootSubalgebra h H) : ι (X : g) • (u : V) = 0 :=
    congrArg (fun x : S ↦ (x : V)) (hu.2.2 X X.property)
  obtain ⟨c, hcu⟩ := hline (u : V) (by rw [huc H, hhighest ψ u hune huc hup])
  have hc : c ≠ 0 := fun hz ↦ hune (by simpa only [hz, zero_smul] using hcu)
  have hvS : v ∈ S := by
    have hm := (S.restrictScalars ℂ).smul_mem c⁻¹ u.property
    change c⁻¹ • (u : V) ∈ S at hm
    rw [hcu, smul_smul, inv_mul_cancel₀ hc, one_smul] at hm
    exact hm
  exact top_unique (by rw [← hspan]; exact Submodule.span_le.mpr (by simpa using hvS))

theorem isSimpleModule_verma_quotient_of_comparison
    [Module.Finite ℂ g] [IsKilling ℂ g]
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hp : positiveRootSubalgebra h H ≤ b)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (hdp : ∀ X : positiveRootSubalgebra h H, d ((positiveRootSubalgebra h H).inclusion hp X) 1 = 0)
    (hunique : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module U V]
      [IsScalarTower ℂ U V] [SMulCommClass U ℂ V] [Module.Finite ℂ V]
      (v : V), v ≠ 0 → (∀ Y : h, ι (Y : g) • v = χ Y • v) →
      (∀ X : positiveRootSubalgebra h H, ι (X : g) • v = 0) →
      ∀ (ζ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ), (∀ (z : Subalgebra.center ℂ U) (x : V), z.val • x = ζ z • x) →
      ∀ (ψ : Module.Dual ℂ h) (x : V), x ≠ 0 →
      (∀ Y : h, ι (Y : g) • x = ψ Y • x) →
      (∀ X : positiveRootSubalgebra h H, ι (X : g) • x = 0) → ψ = χ)
    (N : Submodule U (compactLieInducedModule b d))
    (hfin : Module.Finite ℂ (compactLieInducedModule b d ⧸ N))
    (hv : N.mkQ (compactLieInducedGenerator b d 1) ≠ 0) :
    IsSimpleModule U (compactLieInducedModule b d ⧸ N) := by
  let V := compactLieInducedModule b d ⧸ N
  let v : V := N.mkQ (compactLieInducedGenerator b d 1)
  let : Module.Finite ℂ V := hfin
  have hvc (Y : h) : ι (Y : g) • v = χ Y • v := by
    have he := verma_quotient_generator_action b d N (h.inclusion hb Y)
    change ι (Y : g) • v = d (h.inclusion hb Y) 1 • v at he
    rw [hd] at he
    exact he
  have hvp (X : positiveRootSubalgebra h H) : ι (X : g) • v = 0 := by
    have he := verma_quotient_generator_action b d N ((positiveRootSubalgebra h H).inclusion hp X)
    change ι (X : g) • v = d ((positiveRootSubalgebra h H).inclusion hp X) 1 • v at he
    rw [hdp, zero_smul] at he
    exact he
  obtain ⟨ζ, hζ, _⟩ := existsUnique_verma_quotient_centralCharacter h b hb H hc d χ hd N hv
  apply isSimpleModule_of_cyclic_highest_line h H χ v hv
  · exact verma_quotient_generator_span b d N
  · intro x hx
    exact verma_quotient_highest_line h b hb H hc d χ hd N x hx
  · exact hunique V v hv hvc hvp ζ hζ

end ClassicalFPP.SectionFive
