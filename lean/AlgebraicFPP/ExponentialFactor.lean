import AlgebraicFPP.ExponentialFixed

/-! Images of one-parameter subgroups in closed subgroups. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open scoped RingTheory.LinearMap
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {t : ℝ}

theorem Exponential.precomp {D : AlgebraicGroupLieAlgebra ℂ B} {p : B →ₐ[ℂ] ℂ}
    (h : Exponential D t p) (f : A →ₐc[ℂ] B) :
    Exponential (coordinateTangentMap f D) t (p.comp f.toAlgHom) := by
  intro x
  have ht : toConv (tangentFunctional A (coordinateTangentMap f D)) =
      CompactHecke.pullback f.toCoalgHom (toConv (tangentFunctional B D)) :=
    congrArg toConv (coordinateTangentMap_functional f D)
  simp only [ht,← map_pow]
  exact h (f x)

/-- The exponential of a tangent to a closed subgroup belongs to that
subgroup. In particular this applies to a closed subgroup in a quotient. -/
theorem Exponential.factor {D : AlgebraicGroupLieAlgebra ℂ B} {p : A →ₐ[ℂ] ℂ}
    (r : A →ₐc[ℂ] B) (hr : Function.Surjective r)
    (h : Exponential (coordinateTangentMap r D) t p) :
    ∃ q : B →ₐ[ℂ] ℂ, q.comp r.toAlgHom = p := by
  have ht : toConv (tangentFunctional A (coordinateTangentMap r D)) =
      CompactHecke.pullback r.toCoalgHom (toConv (tangentFunctional B D)) :=
    congrArg toConv (coordinateTangentMap_functional r D)
  have hk : RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom := by
    intro x hx
    change r x = 0 at hx
    change p x = 0
    rw [← (h x).tsum_eq]
    refine (tsum_congr (g := fun _ : ℕ ↦ (0 : ℂ)) ?_).trans tsum_zero
    intro n
    simp only [ht,← map_pow]
    change ((t ^ n / n.factorial : ℝ) : ℂ) *
      (toConv (tangentFunctional B D) ^ n).ofConv (r x) = 0
    rw [hx,map_zero,mul_zero]
  exact ⟨AlgHom.liftOfSurjective r.toAlgHom hr p hk,AlgHom.liftOfSurjective_comp _ hr p hk⟩

end ClassicalFPP.CompactFactor
