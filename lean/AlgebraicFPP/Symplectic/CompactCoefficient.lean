import AlgebraicFPP.Symplectic.CompactVariation

/-! Compact evaluation at the identity and restriction to a finite span. -/

noncomputable section
open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

namespace CompactVariation

variable {A g W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] [AddCommGroup W] [Module ℂ W]
    {S : Representations.{0} P} (D : CompactVariation S W)

/-- A nonzero compact subrepresentation has nonzero inducing evaluation.
Indeed its compact translates are already contained in the subspace. -/
theorem exists_coefficient {V : Type} [AddCommGroup V] [Module ℂ V]
    (u : V →ₗ[ℂ] S.V) (hu : u ≠ 0)
    (stable : ∀ (k : WithConv (A →ₐ[ℂ] ℂ)) v,
      atPoint k.ofConv S.coaction (u v) ∈ LinearMap.range u) :
    ∃ φ : Module.Dual ℂ W, (φ.comp D.value).comp u ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, D.value (u v) ≠ 0 := by
    by_contra! he
    apply hu
    apply LinearMap.ext
    intro x
    apply D.separates
    intro k
    obtain ⟨y,hy⟩ := stable k x
    rw [← hy,he]
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  exact ⟨φ,fun e ↦ hφ (LinearMap.congr_fun e v)⟩

end CompactVariation

/-- The finite-dimensional span of the target compact type and the
first variation retains the equality of projected actions and the
evaluation functional, even in an infinite-dimensional standard module. -/
theorem finite_compact_span {V : Type} [AddCommGroup V] [Module ℂ V]
    {n m : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] V) (f : (Fin m → ℂ) →ₗ[ℂ] V)
    (u : Module.Dual ℂ V) :
    ∃ (N : ℕ) (i : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ))
      (j : (Fin m → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (ψ : Module.Dual ℂ (Fin N → ℂ)),
      (∀ x y, e x = f y → i x = j y) ∧ ∀ y, ψ (j y) = u (f y) := by
  let U := LinearMap.range e ⊔ LinearMap.range f
  let a := e.codRestrict U (fun x ↦ (le_sup_left : LinearMap.range e ≤ U) ⟨x,rfl⟩)
  let b := f.codRestrict U (fun y ↦ (le_sup_right : LinearMap.range f ≤ U) ⟨y,rfl⟩)
  let E := (Module.finBasis ℂ U).equivFun
  refine ⟨_,E.toLinearMap.comp a,E.toLinearMap.comp b,
    (u.comp U.subtype).comp E.symm.toLinearMap,?_,?_⟩
  · intro x y h
    exact congrArg E (show a x = b y from Subtype.ext h)
  intro y
  change u (E.symm (E (b y)) : U) = _
  rw [LinearEquiv.symm_apply_apply] <;> rfl

end ClassicalFPP.OrdinaryInduction
