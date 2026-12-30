import AlgebraicFPP.Symplectic.ComplexMixedTrace
import AlgebraicFPP.Symplectic.TraceCoordinates
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.RealPointHermitianAlgebraic
import SharedGK.Modules.Structure

/-! Unitarity of an algebraic compact realization from its inducing form. -/
noncomputable section
open WithConv TauCeti.Comodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g E : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup E] [Module ℂ E] {P : GKCoordinates B g} [R : P.Presentation]
    (X : Representations P) (Γ : PairConjugation P)

/-- Suppose the compact translates of evaluation separate vectors.
If the sum of the two evaluated infinitesimal actions is the parabolic
trace times the inducing form, integration of its translates defines a
positive definite invariant form on the module. -/
theorem unitarizable_of_parabolic_trace
    {K : Type*} [Group K] (p : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (Λ : B →ₗ[ℂ] ℂ) (hone : Λ 1 = 1)
    (htr : ∀ k a, Λ (atPoint (p k).ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (hreal : ∀ a, Λ (Γ.coordinate.equiv a) = conj (Λ a))
    (hpos : ∀ a ≠ 0, 0 < (Λ (Γ.coordinate.equiv a * a)).re)
    (ev : X.V →ₗ[ℂ] E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : ∀ e ≠ 0, 0 < (b e e).re)
    (hsepX : ∀ x, (∀ k, ev (atPoint (p k).ofConv X.coaction x) = 0) → x = 0)
    (q : LieSubalgebra ℂ g) (t : TraceCoordinates P q)
    (hpar : ∀ (U : q) x y,
      b (ev (X.action (Γ.lie U.val) x)) (ev y) + b (ev x) (ev (X.action U.val y)) =
        LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) * b (ev x) (ev y)) :
    X.IsUnitarizable Γ := by
  have hB : AlgebraicPointsSeparate B := fun a b h ↦ hsep a b fun k ↦ h (p k).ofConv
  have hstar (k : K) (a : B) :
      (p k).ofConv (Γ.coordinate.equiv a) = conj ((p k).ofConv a) := by
    have h := congrArg (fun f : WithConv (B →ₐ[ℂ] ℂ) ↦ f.ofConv a) (hp k)
    change conj ((p k).ofConv (Γ.coordinate.equiv a)) = (p k).ofConv a at h
    exact (Complex.conj_conj _).symm.trans (congrArg conj h)
  let E₀ := Representation.Equiv.refl ((pointRepresentation X.coaction).comp p)
  let H := GKCoordinates.algebraicMixedEvaluationForm X X Γ.coordinate hB ev ev b Λ
  obtain ⟨F, hF, hFp, hEq, _, hK⟩ :=
    GKCoordinates.algebraicMixedEvaluationForm_compact_normalization X X Γ.coordinate hB
      ev ev b Λ p hsep hp hstar htr hreal hpos hs hb hsepX E₀ (fun _ ↦ rfl)
  have hHF : H = F := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hEq x y
  have hH : H.IsSymm := hHF.symm ▸ hF
  have hHp : ∀ v ≠ 0, 0 < (H v v).re := hHF.symm ▸ hFp
  have hInv := hermitian_at_complexPoints_of_fixedPoints Γ.coordinate X.coaction H
    (fun k ↦ p k) hsep hp hK
  refine ⟨⟨H, hH, ?_, hInv⟩, hHp⟩
  intro Z x y
  let a := q.incl.toLinearMap.comp t.projection
  let tr := (LinearMap.trace ℂ q).comp ((LieAlgebra.ad ℂ q).toLinearMap.comp t.projection)
  have hleft := (compactCoordinateFunctional_convolution (fun k ↦ p k) hsep Λ hone htr).1
  have h := GKCoordinates.algebraicMixedEvaluationForm_complex_invariant X X Γ hB ev ev b Λ
    (fun k ↦ p k) hsep hp hleft t.tangent (fun i w ↦ R.adjoint_differential (t.tangent i) w)
    a t.coefficient tr t.decompose t.trace (Γ.lie Z) (fun w ↦ hpar (t.projection w)) x y
  rw [Γ.involutive] at h
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left h

end ClassicalFPP.CompactMultiplicity
