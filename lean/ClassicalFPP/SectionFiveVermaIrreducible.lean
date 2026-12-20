import ClassicalFPP.SectionFiveHighestWeightDetermination

/-! Every nonzero finite quotient of a dominant symplectic Verma module is irreducible. -/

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

theorem isSimpleModule_finite_symplectic_verma_quotient
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (H : 𝔥) (hreg : ∀ α : (𝔥).root, (α.1 H).re ≠ 0)
    (hbase : ∀ α, base.IsPos α ↔ 0 < (α.1 H).re)
    (μ : Weight (n + 1)) (hμ : Antitone μ)
    (hb : 𝔥 ≤ nonnegativeRootSubalgebra 𝔥 H)
    (hp : positiveRootSubalgebra 𝔥 H ≤ nonnegativeRootSubalgebra 𝔥 H)
    (d : nonnegativeRootSubalgebra 𝔥 H →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hd : ∀ Y : 𝔥, d ((𝔥).inclusion hb Y) 1 = minusculeRowWeight (fun i ↦ (μ i : ℂ)) Y)
    (hdp : ∀ X : positiveRootSubalgebra 𝔥 H,
      d ((positiveRootSubalgebra 𝔥 H).inclusion hp X) 1 = 0)
    (N : Submodule U (compactLieInducedModule (nonnegativeRootSubalgebra 𝔥 H) d))
    (hfin : Module.Finite ℂ (compactLieInducedModule (nonnegativeRootSubalgebra 𝔥 H) d ⧸ N))
    (hv : N.mkQ (compactLieInducedGenerator _ d 1) ≠ 0) :
    IsSimpleModule U (compactLieInducedModule (nonnegativeRootSubalgebra 𝔥 H) d ⧸ N) := by
  have hc : IsCompl (positiveRootSubalgebra 𝔥 (-H)).toSubmodule
      (nonnegativeRootSubalgebra 𝔥 H).toSubmodule := by
    simpa only [neg_neg] using isCompl_positive_nonpositive_rootSubalgebra 𝔥 (-H)
  refine isSimpleModule_verma_quotient_of_comparison 𝔥 _ hb H hp hc d
    (minusculeRowWeight (fun i ↦ (μ i : ℂ))) hd hdp ?_ N hfin hv
  intro V _ _ _ _ _ _ v hv hvc hvp ζ hζ ψ x hx hxc hxp
  exact symplectic_highest_weight_eq (n := n) (V := V) base s hcoord H hreg hbase
    μ hμ v hv hvc hvp ζ hζ ψ x hx hxc hxp

end ClassicalFPP.SectionFive
