import AlgebraicFPP.CompactOrbitRealPoints
import AlgebraicFPP.Symplectic.HermitianInduction
import AlgebraicFPP.Symplectic.CompactHaar

/-! The scalar case of the parabolic trace identity. -/
noncomputable section
open WithConv Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}
  {V : Type} [AddCommGroup V] [Module ℂ V]

open CompactMultiplicity

/-- Let a scalar evaluation distinguish vectors through its compact
translates. If its character and its conjugate sum to the parabolic
trace, integration supplies a positive definite invariant form. -/
theorem unitarizable_of_scalar_trace
    (Γ : PairConjugation P) {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (p : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
    (hs : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (f : Module.Dual ℂ Z.V)
    (hf : ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0)
    (q : LieSubalgebra ℂ g) (t : TraceCoordinates P q)
    (ha : ∀ U : q, ∃ a b : ℂ, conj a + b = LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) ∧
      (∀ v, f (Z.action (Γ.lie U.val) v) = a * f v) ∧
      ∀ v, f (Z.action U.val v) = b * f v) :
    Z.IsUnitarizable Γ := by
  obtain ⟨Λ,h₁,_,ht,hr,hpos⟩ := exists_positive_compact_integral Γ.coordinate p hc hs hp
  let h := innerₛₗ ℂ (E := ℂ)
  have hsymm : h.IsSymm := ⟨fun u v ↦ inner_conj_symm v u⟩
  have hpositive (v : ℂ) (hv : v ≠ 0) : 0 < (h v v).re :=
    (re_inner_self_pos (𝕜 := ℂ) (x := v)).2 hv
  refine unitarizable_of_parabolic_trace Z Γ p hs hp Λ h₁ ht hr hpos f h hsymm hpositive
    (evaluation_separate_of_points (Z := Z) f hf (fun k ↦ p k) hs) q t ?_
  intro U x y
  obtain ⟨a,b,hab,ha,hb⟩ := ha U
  rw [ha,hb,← hab,← smul_eq_mul a (f x),← smul_eq_mul b (f y),map_smulₛₗ,
    LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,add_mul]

end Representations

end ClassicalFPP
