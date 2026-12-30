import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! Central operators of commuting summands. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra
variable {l g V : Type} [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

/-- A central operator of a summand acts by a module endomorphism.
For every element of the ambient algebra it suffices to subtract an
element of the summand which has the same adjoint action there. -/
theorem factor_operator_commutes (j : g →ₗ⁅ℂ⁆ l)
    (hj : ∀ X : l, ∃ Y : g, ∀ a, ⁅j a,X - j Y⁆ = 0)
    (z : Subalgebra.center ℂ (U g)) (X : l) (v : V) :
    lift ℂ (ρ.comp j) z.val (ρ X v) = ρ X (lift ℂ (ρ.comp j) z.val v) := by
  obtain ⟨Y,hY⟩ := hj X
  let d := ρ.comp j
  let T := lift ℂ d
  have h₁ : T z.val (ρ (j Y) v) = ρ (j Y) (T z.val v) := by
    have h := congrArg T (Subalgebra.mem_center_iff.mp z.property (ι₀ Y))
    simp only [T,map_mul,lift_ι_apply] at h
    exact DFunLike.congr_fun h.symm v
  have hc (a : g) (u : V) :
      ρ (X - j Y) (d a u) = d a (ρ (X - j Y) u) := by
    have h := congrArg ρ (hY a)
    rw [ρ.map_lie,map_zero,Ring.lie_def] at h
    exact DFunLike.congr_fun (sub_eq_zero.mp h).symm u
  have h₂ := SectionThree.intertwines_enveloping_lift d d (ρ (X - j Y)) hc z.val v
  change ρ (X - j Y) (T z.val v) = T z.val (ρ (X - j Y) v) at h₂
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,h₁] at h₂
  exact (sub_left_inj.mp h₂).symm

end SectionFour

end ClassicalFPP
