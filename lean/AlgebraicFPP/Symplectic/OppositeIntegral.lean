import AlgebraicFPP.Symplectic.HermitianInduction

/-! The invariant pairing of normalized inductions at opposite parameters. -/
noncomputable section
open WithConv TauCeti.Comodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open RationalComodule CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Ordinary opposite-parameter duality on specified algebraic joint modules. -/
structure OrdinaryKnappSteinOppositePairing {A g₀ K : Type}
    [CommRing A] [HopfAlgebra ℂ A] [LieRing g₀] [LieAlgebra ℝ g₀] [Group K]
    (P : GKCoordinates A (ℂ ⊗[ℝ] g₀)) [P.Presentation]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (X Y : Representations.{0} P) where
  compactEquiv : Representation.Equiv
    ((pointRepresentation X.coaction).comp κ) ((pointRepresentation Y.coaction).comp κ)
  mixed : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ
  separating : mixed.SeparatingLeft
  compact_invariant : ∀ k v w,
    mixed (((pointRepresentation Y.coaction).comp κ) k v)
      (((pointRepresentation X.coaction).comp κ) k w) = mixed v w
  real_invariant : ∀ (Z : g₀) v w,
    mixed (Y.action ((1 : ℂ) ⊗ₜ[ℝ] Z) v) w + mixed v (X.action ((1 : ℂ) ⊗ₜ[ℝ] Z) w) = 0
  reference : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ
  reference_symmetric : reference.IsSymm
  reference_positive : ∀ v, v ≠ 0 → 0 < (reference v v).re
  reference_invariant : ∀ k v w,
    reference (((pointRepresentation X.coaction).comp κ) k v)
      (((pointRepresentation X.coaction).comp κ) k w) = reference v w
  normalization : ∀ v w, mixed (compactEquiv v) w = reference v w

variable {B g₀ E : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup E] [Module ℂ E] {P : GKCoordinates B (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    (X Y : Representations.{0} P) (Γ : PairConjugation P)

/-- Integrate the inducing form on compact translates of the two
evaluations. The trace condition on the parabolic implies infinitesimal
invariance. The pairing is positive definite after identifying the two
compact representations. -/
theorem oppositePairing_of_parabolic_trace
    (hΓ : ∀ Z : g₀, Γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Z) = (1 : ℂ) ⊗ₜ[ℝ] Z)
    {K : Type} [Group K] (p : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (Λ : B →ₗ[ℂ] ℂ) (hone : Λ 1 = 1)
    (htr : ∀ k a, Λ (atPoint (p k).ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (hreal : ∀ a, Λ (Γ.coordinate.equiv a) = conj (Λ a))
    (hpos : ∀ a ≠ 0, 0 < (Λ (Γ.coordinate.equiv a * a)).re)
    (evX : X.V →ₗ[ℂ] E) (evY : Y.V →ₗ[ℂ] E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : ∀ e ≠ 0, 0 < (b e e).re)
    (hsepY : ∀ y, (∀ k, evY (atPoint (p k).ofConv Y.coaction y) = 0) → y = 0)
    (e : Representation.Equiv ((pointRepresentation X.coaction).comp p)
      ((pointRepresentation Y.coaction).comp p)) (he : ∀ x, evY (e x) = evX x)
    (q : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀)) (t : TraceCoordinates P q)
    (hpar : ∀ (U : q) y x,
      b (evY (Y.action (Γ.lie U.val) y)) (evX x) + b (evY y) (evX (X.action U.val x)) =
        LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) * b (evY y) (evX x)) :
    Nonempty (OrdinaryKnappSteinOppositePairing P p X Y) := by
  have hB : AlgebraicPointsSeparate B := fun a b h ↦ hsep a b fun k ↦ h (p k).ofConv
  have hstar (k : K) (a : B) :
      (p k).ofConv (Γ.coordinate.equiv a) = conj ((p k).ofConv a) := by
    have h := congrArg (fun f : WithConv (B →ₐ[ℂ] ℂ) ↦ f.ofConv a) (hp k)
    change conj ((p k).ofConv (Γ.coordinate.equiv a)) = (p k).ofConv a at h
    exact (Complex.conj_conj _).symm.trans (congrArg conj h)
  let H := GKCoordinates.algebraicMixedEvaluationForm Y X Γ.coordinate hB evY evX b Λ
  have he' (y : Y.V) : evX (e.symm y) = evY y := by
    rw [← he, Representation.Equiv.apply_symm_apply]
  obtain ⟨F, hF, hFp, hEq, hnd, hK⟩ :=
    GKCoordinates.algebraicMixedEvaluationForm_compact_normalization Y X Γ.coordinate hB
      evY evX b Λ p hsep hp hstar htr hreal hpos hs hb hsepY e.symm he'
  let C := (F.comp e.toLinearEquiv.toLinearMap).compl₂ e.toLinearEquiv.toLinearMap
  have hnorm (x y : X.V) : H (e x) y = C x y := by
    have h := hEq (e x) (e y)
    rw [Representation.Equiv.symm_apply_apply] at h
    exact h
  refine ⟨⟨e, H, hnd, hK, ?_, C, ⟨fun x y ↦ hF.eq (e x) (e y)⟩,
    fun x hx ↦ hFp (e x) (fun h ↦ hx (e.injective (h.trans
      (map_zero e.toLinearEquiv).symm))), ?_, hnorm⟩⟩
  · intro Z y x
    let a := q.incl.toLinearMap.comp t.projection
    let tr := (LinearMap.trace ℂ q).comp ((LieAlgebra.ad ℂ q).toLinearMap.comp t.projection)
    have hleft := (compactCoordinateFunctional_convolution (fun k ↦ p k) hsep Λ hone htr).1
    have h := GKCoordinates.algebraicMixedEvaluationForm_complex_invariant Y X Γ hB evY evX b Λ
      (fun k ↦ p k) hsep hp hleft t.tangent (fun i w ↦ R.adjoint_differential (t.tangent i) w)
      a t.coefficient tr t.decompose t.trace ((1 : ℂ) ⊗ₜ[ℝ] Z) (fun w ↦ hpar (t.projection w)) y x
    rw [hΓ] at h
    exact h
  · intro k x y
    have hk : e (((pointRepresentation X.coaction).comp p) k x) =
        ((pointRepresentation Y.coaction).comp p) k (e x) :=
      e.toIntertwiningMap.isIntertwining _ _ k x
    rw [← hnorm, ← hnorm, hk]
    exact hK k (e x) y

end ClassicalFPP.SectionFive
