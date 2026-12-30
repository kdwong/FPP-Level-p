import AlgebraicFPP.RestrictedDefiningColumns
import AlgebraicFPP.IntegrableLieSubmodules
import ClassicalFPP.ProductCoordinateTangent

/-! The full differential of the action on an invariant collection of columns. -/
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

theorem RationalMatrixDifferential.matrix_action
    (p : Fin n ≃ I) (M : 𝔨 → Matrix I I ℂ)
    (hX : RationalMatrixDifferential (fun t ↦ (M t).submatrix p p)) :
    ∃ c : TauCeti.Comodule ℂ B (I → ℂ),
      letI := c
      ∀ t (x : I → ℂ), lieAction (B := B) (I → ℂ) t x = (M t) *ᵥ x := by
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
  refine ⟨transport d j,fun t x ↦ ?_⟩
  funext i
  have he (y : I → ℂ) (k : Fin n) : b.repr (j y) k = y (p k) :=
    congrFun (b.equivFun.apply_symm_apply (f y)) k
  have ht : lieAction (B := B) V t (j x) = j (lieAction (B := B) (I → ℂ) t x) :=
    differential_natural t (transportHom d j) x
  have hm := congrFun (LinearMap.toMatrix_mulVec_repr b b (lieAction (B := B) V t) (j x))
    (p.symm i)
  rw [hd,ht,he,p.apply_symm_apply] at hm
  refine hm.symm.trans ?_
  simp only [mulVec,dotProduct,Matrix.submatrix_apply,p.apply_symm_apply,he]
  exact Fintype.sum_equiv p _ _ (fun _ ↦ rfl)

theorem rational_row_matrices [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hB : AlgebraicPointsSeparate B) (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B V) (b : Basis J ℂ V)
    (X : 𝔨 → Matrix J J ℂ)
    (hd : letI := d
          ∀ t, LinearMap.toMatrix b b (lieAction (B := B) V t) = X t)
    (u : I → J) (hu : Function.Injective u)
    (hs : ∀ t i j, X t i (u j) ≠ 0 → i ∈ Set.range u) :
    ∃ c : TauCeti.Comodule ℂ B (I → ℂ),
      letI := c
      ∀ t (x : I → ℂ), lieAction (B := B) (I → ℂ) t x =
        (X t).submatrix u u *ᵥ x := by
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
  exact RationalMatrixDifferential.matrix_action p (fun t ↦ (X t).submatrix u u) h

end ClassicalFPP.CompactFactor
