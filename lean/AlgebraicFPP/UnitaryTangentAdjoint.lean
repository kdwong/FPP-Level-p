import SharedGK.Modules.Basic
import ClassicalFPP.CoordinateTangentConjugation
import ClassicalFPP.RationalTangent
import ClassicalFPP.RealPointHermitianAlgebraic
import AlgebraicFPP.CompactRealization
import ClassicalFPP.SectionSevenLaurentParity

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Differentiating the column orthonormality identities at the identity
gives the negative conjugate transpose on the complexified tangent space. -/
theorem tangent_negative_adjoint {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (γ : CoordinateConjugation A) (W : Matrix J J A)
    (hε : ∀ i j, Coalgebra.counit (R := ℂ) (W i j) = if i = j then 1 else 0)
    (hu : ∀ i j, ∑ k, γ.equiv (W k i) * W k j = if i = j then 1 else 0)
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    W.map (tangentFunctional A (γ.tangent D)) =
      -(W.map (tangentFunctional A D)).conjTranspose := by
  have hz : tangentFunctional A D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  ext i j
  have h := congrArg (tangentFunctional A D) (hu j i)
  rw [map_sum, show tangentFunctional A D (if j = i then 1 else 0) = 0 by split <;> simp [hz]] at h
  have hc (m l : J) : conj (if m = l then (1 : ℂ) else 0) = if m = l then 1 else 0 := by
    split <;> simp
  simp only [tangentFunctional_mul, γ.counit, hε, hc, map_zero, map_one,
    hz, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, one_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_self] at h
  rw [← γ.functional_tangent D]
  change conj (tangentFunctional A D (γ.equiv (W i j))) =
    -conj (tangentFunctional A D (W j i))
  rw [← map_neg]
  apply congrArg
  exact eq_neg_of_add_eq_zero_left h

/-- The required identities in the coordinate algebra follow by evaluation
on a separating compact group of real points. -/
theorem column_unitary_identity {B : Type} [CommRing B] [HopfAlgebra ℝ B]
    (K : CompactRealization B) (W : Matrix J J (ℂ ⊗[ℝ] B))
    (h : ∀ k : B →ₐ[ℝ] ℝ, W.map (complexPoint B k) ∈ unitary (Matrix J J ℂ)) (i j : J) :
    ∑ k, (CoordinateConjugation.complexification B).equiv (W k i) * W k j =
      if i = j then 1 else 0 := by
  apply K.separating
  intro k
  let p := complexPoint B (K.point k).ofConv
  have hp (x : ℂ ⊗[ℝ] B) :
      p ((CoordinateConjugation.complexification B).equiv x) = conj (p x) := by
    have e := congrArg (fun q ↦ q.ofConv x)
      (complexificationConjugation_fixed_realPoint (K.point k).ofConv)
    rw [CoordinateConjugation.point_apply] at e
    exact (Complex.conj_conj _).symm.trans (congrArg conj e)
  have he : (W.map p).conjTranspose * W.map p = 1 := (h (K.point k).ofConv).1
  have he' := congrArg (fun X : Matrix J J ℂ ↦ X i j) he
  rw [Matrix.mul_apply, Matrix.one_apply] at he'
  change p _ = p _
  rw [show p (if i = j then 1 else 0) = (if i = j then 1 else 0) by split <;> simp]
  simp only [map_sum, map_mul, hp]
  exact he'

end ClassicalFPP.CompactFactor
