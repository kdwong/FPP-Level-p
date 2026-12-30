import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Differentiation of a compact fixed vector in the algebraic pair. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
namespace ClassicalFPP.ABPTV
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup W] [Module ℂ W] {P : HarishChandraPair K g}

/-- The embedded Lie algebra of the compact group kills a compact fixed vector. -/
theorem fixed_lie_zero (X : GK.{0} P) (u : X.V)
    (hu : ∀ k, X.compactAction k u = u) (Y : P.group.Lie) :
    X.lieAction (P.embedding Y) u = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨a,ha,hd⟩ := X.isGK.2.2 Y u f
  have he : a = f u • (1 : P.group.Coord) := by
    apply P.group.separates
    intro k
    rw [ha,hu,map_smul,map_one,smul_eq_mul,mul_one]
  have h₁ : P.group.tangent Y 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (Y.val 1) = 0
    rw [Derivation.map_one_eq_zero,map_zero]
  rw [← hd,he,map_smul,h₁,smul_zero]

/-- To compute the derivative of a spherical vector it suffices to
evaluate at the identity and use the parabolic component of the direction.
The compact translates of evaluation are assumed to separate the module. -/
theorem derivative_of_parabolic (X : GK.{0} P) (τ : Representation ℂ K W)
    (u : X.V) (hu : ∀ k, X.compactAction k u = u)
    (f : X.V →ₗ[ℂ] ℂ) (hone : f u = 1)
    (hsep : ∀ x y, (∀ k, f (X.compactAction k x) = f (X.compactAction k y)) → x = y)
    (q : LieSubalgebra ℂ g) (χ : q → ℂ)
    (he : ∀ Z : q, f (X.lieAction Z.val u) = χ Z * f u)
    (D : W → g) (hD : ∀ k w, P.adjoint k (D w) = D (τ k w))
    (a : W → q) (hk : ∀ w, ∃ Y : P.group.Lie, D w = (a w).val + P.embedding Y)
    (c : τ.IntertwiningMap X.compactAction)
    (hc : ∀ w, f (c w) = χ (a w)) (w : W) :
    X.lieAction (D w) u = c w := by
  apply hsep
  intro k
  obtain ⟨Y,hY⟩ := hk (τ k w)
  rw [X.isGK.2.1,hu,hD,← c.isIntertwining τ X.compactAction k w,hc,hY,
    map_add,LinearMap.add_apply,fixed_lie_zero X u hu,add_zero,he,hone,mul_one]

end ClassicalFPP.ABPTV
