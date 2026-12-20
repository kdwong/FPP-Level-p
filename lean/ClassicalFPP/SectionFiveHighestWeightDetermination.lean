import ClassicalFPP.SectionFiveHighestWeightComparison
import ClassicalFPP.SectionFiveHighestIrreducible

/-! A central character determines the highest weight of a finite symplectic module. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem symplectic_highest_weight_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    [SMulCommClass U ℂ V] [Module.Finite ℂ V]
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (H : 𝔥) (hreg : ∀ α : (𝔥).root, (α.1 H).re ≠ 0)
    (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : V) (hv : v ≠ 0)
    (hvc : ∀ Y : 𝔥, ι (Y : 𝔤) • v = minusculeRowWeight (fun i ↦ (μ i : ℂ)) Y • v)
    (hvp : ∀ X : positiveRootSubalgebra 𝔥 H, ι (X : 𝔤) • v = 0)
    (ζ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ)
    (hζ : ∀ (z : Subalgebra.center ℂ U) (x : V), z.val • x = ζ z • x)
    (ψ : Module.Dual ℂ 𝔥) (x : V) (hx : x ≠ 0)
    (hxc : ∀ Y : 𝔥, ι (Y : 𝔤) • x = ψ Y • x)
    (hxp : ∀ X : positiveRootSubalgebra 𝔥 H, ι (X : 𝔤) • x = 0) :
    ψ = minusculeRowWeight (fun i ↦ (μ i : ℂ)) := by
  have hdom (i : base.support) : ∃ m : ℕ, ψ (IsKilling.coroot i.val.val) = (m : ℂ) :=
    enveloping_highest_weight_coroot_nat (g := 𝔤) (V := V) 𝔥 H ψ x hx hxc hxp i.val
      ((hbase i.val).mp (base.isPos_of_mem_support i.property))
  obtain ⟨ν, hν, hψ⟩ := exists_dominant_row_of_simple_coroot_nat ψ base s hcoord hdom
  have hνc (Y : 𝔥) : ι (Y : 𝔤) • x = minusculeRowWeight (fun i ↦ (ν i : ℂ)) Y • x := by
    rw [← hψ]
    exact hxc Y
  have he := dominant_highest_weights_eq_of_centralCharacter (n := n) (V := V)
    base s hcoord H hreg hbase μ ν hμ hν v x hv hx hvc hνc hvp hxp ζ hζ
  exact hψ.trans (congrArg (fun a : Weight (n + 1) ↦ minusculeRowWeight (fun i ↦ (a i : ℂ))) he.symm)

end ClassicalFPP.SectionFive
