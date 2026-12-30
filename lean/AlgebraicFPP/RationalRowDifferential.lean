import AlgebraicFPP.RestrictedDefiningColumns
import AlgebraicFPP.IntegrableLieSubmodules
import ClassicalFPP.ProductCoordinateTangent

/-! Tangent weights of a collection of invariant columns, in arbitrary
finite coordinates. -/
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

open TauCeti.Comodule Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {n : ℕ}
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B

open ABPTV.InvariantDifferentials

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem RationalMatrixDifferential.diagonal_action
    (p : Fin n ≃ I) {X : 𝔨 → Matrix (Fin n) (Fin n) ℂ} (hX : RationalMatrixDifferential X) :
    ∃ c : TauCeti.Comodule ℂ B (I → ℂ),
      letI := c
      ∀ t (ψ : I → ℂ), X t = Matrix.diagonal (ψ ∘ p) →
        ∀ (x : I → ℂ) i, lieAction (B := B) (I → ℂ) t x i = ψ i * x i := by
  obtain ⟨V,_,_,d,b,hd⟩ := hX
  letI := d
  let f : (I → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x j ↦ x (p j)
      invFun := fun x i ↦ x (p.symm i)
      left_inv := fun x ↦ by funext i; simp
      right_inv := fun x ↦ by funext j; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let j := f.trans b.equivFun.symm
  letI := transport d j
  refine ⟨transport d j,fun t ψ hψ x i ↦ ?_⟩
  have he (y : I → ℂ) (k : Fin n) : b.repr (j y) k = y (p k) :=
    congrFun (b.equivFun.apply_symm_apply (f y)) k
  have ht : lieAction (B := B) V t (j x) = j (lieAction (B := B) (I → ℂ) t x) :=
    differential_natural t (transportHom d j) x
  have hm := congrFun (LinearMap.toMatrix_mulVec_repr b b (lieAction (B := B) V t) (j x))
    (p.symm i)
  rw [hd,hψ,ht,he,p.apply_symm_apply] at hm
  exact hm.symm.trans (by simp [mulVec,dotProduct,Matrix.diagonal_apply,he])

theorem rational_row_differential [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hB : AlgebraicPointsSeparate B) (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B V) (b : Basis J ℂ V)
    (X : 𝔨 → Matrix J J ℂ)
    (hd : letI := d
          ∀ t, LinearMap.toMatrix b b (lieAction (B := B) V t) = X t)
    (u : I → J) (hu : Function.Injective u)
    (hs : ∀ t i j, X t i (u j) ≠ 0 → i ∈ Set.range u) :
    ∃ c : TauCeti.Comodule ℂ B (I → ℂ),
      letI := c
      ∀ t (ψ : J → ℂ), X t = Matrix.diagonal ψ →
        ∀ (x : I → ℂ) i, lieAction (B := B) (I → ℂ) t x i = ψ (u i) * x i := by
  let p := (Fintype.equivFin I).symm
  let v := u ∘ p
  have hv := hu.comp p.injective
  have h : RationalMatrixDifferential (fun t ↦ (X t).submatrix v v) := by
    refine rational_basis_columns hB hb (BialgHom.id ℂ B) d b v hv X ?_ ?_
    · letI := d
      intro t
      rw [coordinateTangentMap_id]
      exact hd t
    intro t i k hn
    obtain ⟨l,rfl⟩ := hs t i (p k) hn
    exact ⟨p.symm l,by simp [v]⟩
  obtain ⟨c,hc⟩ := h.diagonal_action p
  refine ⟨c,fun t ψ hψ ↦ hc t (ψ ∘ u) ?_⟩
  rw [hψ]
  ext i j
  simp [Matrix.diagonal_apply, v, hu.eq_iff]

end ClassicalFPP.CompactFactor
