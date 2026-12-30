import AlgebraicFPP.WeightSupport
import ClassicalFPP.RationalTangentJordan

/-! Integral changes of generalized weights on the rational representations
of an affine group. -/
noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.WeightLattice
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 500000

universe u
variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A]
  (D : AlgebraicGroupLieAlgebra ℂ A)

/-- The locally finite regular action supplies a finitely generated group of degrees. -/
theorem tangent_support [Algebra.FiniteType ℂ A] :
    ∃ W : Submodule ℤ ℂ, W.FG ∧ Supported D.val W := by
  apply exists_support
  have h := iSup_tangentGenEigenspaces_eq_top (V := A) D
  rw [regular_lieAction_eq_derivation D] at h
  exact h

variable {W : Submodule ℤ ℂ} (h : Supported D.val W)
  {V : Type u} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]

private theorem coefficient_equivariant (φ : Module.Dual ℂ V) (v : V) :
    (matrixCoefficientHom (B := A) φ) (lieAction V D v) =
      D.val.toLinearMap ((matrixCoefficientHom (B := A) φ) v) :=
  (differential_natural D (matrixCoefficientHom (B := A) φ) v).symm.trans
    (LinearMap.congr_fun (regular_lieAction_eq_derivation D) _)

include h in
/-- The same additive group contains every weight on every rational module. -/
theorem degree_mem {v : V} (hv : v ≠ 0) {a : ℂ} (he : lieAction V D v = a • v) :
    a ∈ W := by
  by_contra ha
  apply hv
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let c := matrixCoefficientHom (B := A) φ
  have hc : c v = 0 := by
    by_contra hn
    apply ha
    refine Supported.mem D.val W h hn ?_
    change D.val.toLinearMap (c v) = _
    rw [← coefficient_equivariant D φ, he, map_smul]
  have e : Coalgebra.counit (R := ℂ) (c v) = φ v := counit_matrixCoefficient φ v
  rw [hc, map_zero] at e
  exact e.symm

include h in
/-- An additive function on the group of degrees acts simultaneously on all
rational modules. The new tangent vector is obtained by evaluating the
corresponding derivation at the identity. -/
theorem tangent_of_degrees (χ : W →ₗ[ℤ] ℂ) :
    ∃ N : AlgebraicGroupLieAlgebra ℂ A,
      ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U],
      ∀ a : W, ∀ v ∈ (lieAction U D).maxGenEigenspace (a : ℂ),
        lieAction U N v = χ a • v := by
  let ε : A →ₗ[ℂ] ℂ := Coalgebra.counit
  let T := transformed D.val W h χ
  letI := counitAlgebra ℂ A
  let t := evaluateDerivationAtIdentity ℂ A T
  let N := identityDerivationEquivLeftInvariant ℂ A t
  have hε (x : A) : tangentFunctional A N x = ε (diagonal D.val W h χ x) :=
    counit_extendIdentityDerivation ℂ A t x
  refine ⟨N, fun U _ _ _ a v hv ↦ ?_⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let c := matrixCoefficientHom (B := A) φ
  have hm := map_maxGenEigenspace_of_intertwining (f := lieAction U D)
    (g := D.val.toLinearMap) c.toLinearMap (coefficient_equivariant D φ) (a : ℂ) hv
  rw [map_sub, ← evaluate_matrixCoefficient_tangent N φ v, hε]
  change ε (diagonal D.val W h χ (c.toLinearMap v)) - φ (χ a • v) = 0
  rw [diagonal_apply D.val W h χ a hm, map_smul, map_smul]
  exact sub_eq_zero.mpr (congrArg (χ a • ·) (counit_matrixCoefficient φ v))

end ClassicalFPP.WeightLattice
