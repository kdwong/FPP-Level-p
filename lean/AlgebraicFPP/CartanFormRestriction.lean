import AlgebraicFPP.IntrinsicCartanForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRadical

/-! A Cartan involution on a centerless invariant subalgebra. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor

variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L)

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] (τ : g ≃ₗ⁅ℝ⁆ g) (hτ : IsCartanInvolution τ)
  (f : L →ₗ⁅ℝ⁆ g) (hf : Function.Injective f) (he : ∀ x, f (θ x) = τ (f x))

include hτ hf he in
/-- The Cartan form of a centerless θ-stable Lie subalgebra is positive
definite with respect to its own Killing form. -/
theorem positive_restriction (hc : ∀ x : L, (∀ y : L, ⁅x,y⁆ = 0) → x = 0) :
    (cartanForm θ).toQuadraticMap.PosDef := by
  let B := cartanForm τ
  have hp (x : L) (hx : x ≠ 0) : 0 < B (f x) (f x) :=
    hτ.2 _ (fun h ↦ hx (hf (h.trans (map_zero f).symm)))
  let q : InnerProductSpace.Core ℝ L :=
    { inner := fun x y ↦ B (f x) (f y)
      conj_inner_symm := fun x y ↦ (cartanForm_isSymm τ hτ.1).eq (f y) (f x)
      re_inner_nonneg := fun x ↦ by
        change 0 ≤ B (f x) (f x)
        by_cases hx : x = 0
        · simp [hx]
        exact (hp x hx).le
      add_left := fun x y z ↦ by simp only [map_add,LinearMap.add_apply]
      smul_left := fun x y t ↦ by
        change B (f (t • x)) (f y) = t * B (f x) (f y)
        simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      definite := fun x hx ↦ by
        by_contra hn
        exact (ne_of_gt (hp x hn)) hx }
  refine positive_intrinsic θ q ?_ hc
  intro x y z
  change -killingForm ℝ g (f ⁅x,y⁆) (τ (f z)) =
    -killingForm ℝ g (f y) (τ (f ⁅-θ x,z⁆))
  rw [f.map_lie,f.map_lie,map_neg,he,τ.map_lie,map_neg,hτ.1,neg_lie,map_neg]
  exact congrArg Neg.neg (traceForm_apply_lie_apply' ℝ g g (f x) (f y) (τ (f z)))

include hτ hf he in
theorem killing_restriction (hc : ∀ x : L, (∀ y : L, ⁅x,y⁆ = 0) → x = 0) :
    IsKilling ℝ L :=
  isKilling_of_posDef_cartanForm θ (positive_restriction θ τ hτ f hf he hc)

end ClassicalFPP.CompactFactor
