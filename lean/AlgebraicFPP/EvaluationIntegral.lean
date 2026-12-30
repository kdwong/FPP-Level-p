import AlgebraicFPP.Symplectic.HermitianInduction
import AlgebraicFPP.Symplectic.CompactHaar

/-! A compact integral for a positive invariant form from the parabolic trace. -/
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

variable {B g E : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup E] [Module ℂ E] {P : GKCoordinates B g} [R : P.Presentation]
    (X : Representations.{0} P) (Γ : PairConjugation P)


/-- For a separating family of points, every linear functional on
the coordinate ring extends to a functional on all functions on the
family. Only its values on regular functions enter the formula. -/
private theorem extend_coordinate_functional {K : Type}
    (p : K → WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (Λ : B →ₗ[ℂ] ℂ) :
    ∃ I : (K → ℂ) →ₗ[ℂ] ℂ, ∀ a, I (fun k ↦ (p k).ofConv a) = Λ a := by
  let e : B →ₗ[ℂ] K → ℂ := LinearMap.pi fun k ↦ (p k).ofConv.toLinearMap
  have he : Function.Injective e := fun a b h ↦ hsep a b (fun k ↦ congrFun h k)
  obtain ⟨s, hs⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  refine ⟨Λ.comp s, fun a ↦ ?_⟩
  exact congrArg Λ (LinearMap.congr_fun hs a)

/-- The compact integral with the prescribed inducing form is positive,
invariant, and represents a single functional on compact translates.
This last assertion permits variation of the real split parameter. -/
theorem exists_evaluation_integral_of_trace
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] (p : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hc : ∀ a, Continuous fun k ↦ (p k).ofConv a)
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (ev : X.V →ₗ[ℂ] E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : ∀ e ≠ 0, 0 < (b e e).re)
    (hsepX : ∀ x, (∀ k, ev (atPoint (p k).ofConv X.coaction x) = 0) → x = 0)
    (q : LieSubalgebra ℂ g) (t : TraceCoordinates P q)
    (hpar : ∀ (U : q) x y,
      b (ev (X.action (Γ.lie U.val) x)) (ev y) + b (ev x) (ev (X.action U.val y)) =
        LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) * b (ev x) (ev y)) :
    ∃ (I : (K → ℂ) →ₗ[ℂ] ℂ) (H : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ),
      (∀ v ≠ 0, 0 < (H v v).re) ∧
      (∀ x y, H x y = I (fun k ↦ b (ev (atPoint (p k).ofConv X.coaction x))
        (ev (atPoint (p k).ofConv X.coaction y)))) ∧
      (∀ k x y, H (atPoint (p k).ofConv X.coaction x)
        (atPoint (p k).ofConv X.coaction y) = H x y) ∧
      ∀ Z x y, H (X.action (Γ.lie Z) x) y + H x (X.action Z y) = 0 := by
  obtain ⟨Λ, hone, _, htr, hreal, hpos⟩ :=
    exists_positive_compact_integral Γ.coordinate p hc hsep hp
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
  obtain ⟨I, hI⟩ := extend_coordinate_functional (fun k ↦ p k) hsep Λ
  refine ⟨I, H, hHF.symm ▸ hFp, ?_, hK, ?_⟩
  · intro x y
    let u := mixedEvaluationCoefficient Γ.coordinate hB X.coaction X.coaction ev ev b x y
    have he : (fun k ↦ (p k).ofConv u) = fun k ↦
        b (ev (atPoint (p k).ofConv X.coaction x)) (ev (atPoint (p k).ofConv X.coaction y)) := by
      funext k
      unfold u
      rw [mixedEvaluationCoefficient_atPoint, hp k]
    exact (hI u).symm.trans (congrArg I he)
  intro Z x y
  let a := q.incl.toLinearMap.comp t.projection
  let tr := (LinearMap.trace ℂ q).comp ((LieAlgebra.ad ℂ q).toLinearMap.comp t.projection)
  have hleft := (compactCoordinateFunctional_convolution (fun k ↦ p k) hsep Λ hone htr).1
  exact GKCoordinates.algebraicMixedEvaluationForm_complex_invariant X X Γ hB ev ev b Λ
    (fun k ↦ p k) hsep hp hleft t.tangent (fun i w ↦ R.adjoint_differential (t.tangent i) w)
    a t.coefficient tr t.decompose t.trace Z (fun w ↦ hpar (t.projection w)) x y

end ClassicalFPP.CompactMultiplicity
