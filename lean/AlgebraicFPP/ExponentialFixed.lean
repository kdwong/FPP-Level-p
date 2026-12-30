import AlgebraicFPP.CoordinateDerivative
import ClassicalFPP.RationalLieAction
import ClassicalFPP.ProductCoordinateTangent

/-! Restriction of exponential points and their fixed vectors. -/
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

open TauCeti.Comodule
open scoped RingTheory.LinearMap
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

/-- A point given by the exponential series on every regular function. -/
def Exponential (D : AlgebraicGroupLieAlgebra ℂ A) (t : ℝ) (p : A →ₐ[ℂ] ℂ) : Prop :=
  ∀ a, HasSum (fun n : ℕ ↦ ((t ^ n / n.factorial : ℝ) : ℂ) *
    (toConv (tangentFunctional A D) ^ n).ofConv a) (p a)

variable {D : AlgebraicGroupLieAlgebra ℂ A} {t : ℝ} {p : A →ₐ[ℂ] ℂ}

theorem Exponential.restrict (h : Exponential D t p)
    (r : A →ₐc[ℂ] B) (hs : Function.Surjective r)
    {E : AlgebraicGroupLieAlgebra ℂ B} (he : coordinateTangentMap r E = D)
    {q : B →ₐ[ℂ] ℂ} (hq : ∀ a, q (r a) = p a) :
    Exponential E t q := by
  subst D
  intro b
  obtain ⟨a,rfl⟩ := hs b
  have ht : toConv (tangentFunctional A (coordinateTangentMap r E)) =
      CompactHecke.pullback r.toCoalgHom (toConv (tangentFunctional B E)) :=
    congrArg toConv (coordinateTangentMap_functional r E)
  have hh := h a
  simp only [ht,← map_pow] at hh
  rw [hq]
  exact hh

theorem Exponential.fixed {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : Exponential D t p) (c : TauCeti.Comodule ℂ A V) (v : V)
    (hv : letI := c; lieAction V D v = 0) : atPoint p c v = v := by
  letI := c
  let T := toConv (tangentFunctional A D)
  let R := CompactHecke.comoduleAction (C := A) V
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  let a := matrixCoefficient (C := A) l v
  have he (n : ℕ) : (T ^ n).ofConv a = l ((R T ^ n) v) := by
    rw [← map_pow]
    exact coefficient_component c _ l v
  have hz (n : ℕ) (hn : n ≠ 0) :
      ((t ^ n / n.factorial : ℝ) : ℂ) * (T ^ n).ofConv a = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hc : R T v = 0 := hv
    rw [he,pow_succ (R T),Module.End.mul_apply,hc,map_zero,map_zero,mul_zero]
  have hp : p a = l v := by
    rw [← (h a).tsum_eq,tsum_eq_single 0 hz]
    change ((t ^ 0 / Nat.factorial 0 : ℝ) : ℂ) * (T ^ 0).ofConv a = _
    rw [he]
    simp
  exact (coefficient_component c p.toLinearMap l v).symm.trans hp

end ClassicalFPP.CompactFactor
