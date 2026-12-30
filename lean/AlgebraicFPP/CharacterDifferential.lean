import AlgebraicFPP.CharacterCoefficient

/-! Compact differentiation after division by a character. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)
open RationalComodule

theorem derivative_at (D : AlgebraicGroupLieAlgebra ℂ A) (k : R.K) (v : X.obj.V) :
    R.point k (compactLeftDifferential D (F.coefficient v)) =
      F.value (X.obj.lieAction (P.inclusion D) (X.obj.compactAction k v)) := by
  let N := inCoordinates R X
  letI := N.coaction
  change R.point k (compactLeftDifferential D (matrixCoefficient (C := A) F.value v)) = _
  rw [compactLeftDifferential_matrixCoefficient N.coaction]
  have h := matrixCoefficient_atPoint N.coaction (R.pointsEquiv k)
    (F.value.comp (lieAction X.obj.V D)) v
  rw [show (R.pointsEquiv k).ofConv = R.point k from rfl,← R.action_apply,
    show R.action N.coaction = X.obj.compactAction from N.action_coaction] at h
  change _ = F.value (N.action (P.inclusion D) _)
  rw [N.differential]
  exact h

/-- The infinitesimal scalar of the compact character at $D$. -/
def weight (D : AlgebraicGroupLieAlgebra ℂ A) : ℂ :=
  F.value (X.obj.lieAction (P.inclusion D) F.vector)

theorem derivative_vector (D : AlgebraicGroupLieAlgebra ℂ A) (k : R.K) :
    R.point k (compactLeftDifferential D (F.coefficient F.vector)) =
      F.weight D * F.character k := by
  rw [F.derivative_at,F.eigen,map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem derivative_scale (D : AlgebraicGroupLieAlgebra ℂ A) (k : R.K) (v : X.obj.V) :
    F.value (X.obj.lieAction (P.inclusion D) (X.obj.compactAction k v)) =
      F.weight D * F.value (X.obj.compactAction k v) +
      F.character k * R.point k (compactLeftDifferential D (F.normalizedCoefficient v)) := by
  have h := congrArg (fun f ↦ R.point k (compactLeftDifferential D f)) (F.scale v)
  change R.point k (compactLeftDifferential D (F.coefficient F.vector *
    F.normalizedCoefficient v)) = R.point k (compactLeftDifferential D (F.coefficient v)) at h
  rw [compactLeftDifferential_mul R.separates,map_add,map_mul,map_mul,
    F.derivative_vector,F.character_at,F.derivative_at,mul_assoc,F.scale_at] at h
  exact h.symm

/-- Only the parabolic differential and the compact character enter
the multiplication term in the normalized function. -/
theorem normalized_action {q : LieSubalgebra ℂ g} (χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) = χ U * F.value v)
    {ι : Type} [Fintype ι] (D : ι → AlgebraicGroupLieAlgebra ℂ A)
    (Z : g) (k : R.K) (U : q) (b : ι → ℂ)
    (hs : R.pair.adjoint k Z = U.val + ∑ i, b i • P.inclusion (D i))
    (v : X.obj.V) :
    R.point k (F.normalizedCoefficient (X.obj.lieAction Z v)) =
      (χ U + ∑ i, b i * F.weight (D i)) * R.point k (F.normalizedCoefficient v) +
      ∑ i, b i * R.point k (compactLeftDifferential (D i) (F.normalizedCoefficient v)) := by
  apply mul_left_cancel₀ (F.character_ne k)
  rw [F.scale_at,X.obj.isGK.2.1,hs]
  simp only [map_add,LinearMap.add_apply,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,he,F.derivative_scale,← F.scale_at k v]
  rw [add_mul,Finset.sum_mul,mul_add,mul_add]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,
    mul_left_comm (F.character k),add_assoc]

end CharacterCoefficient
end ClassicalFPP.ABPTV
