import AlgebraicFPP.RationalMatrixColumns
import ClassicalFPP.IsotropicRescaling
import ClassicalFPP.CorestrictionTensor

/-! Restriction of a rational representation to a prescribed family of basis vectors, with arbitrary normalizations of the columns. -/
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
variable (hB : AlgebraicPointsSeparate B)

variable {J V A : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
  [CommRing A] [HopfAlgebra ℂ A]

open IsotropicRescaling

theorem RationalMatrixDifferential.rescaling {X : 𝔨 → Matrix (Fin n) (Fin n) ℂ}
    (hX : RationalMatrixDifferential X) (w : Fin n → ℂˣ) :
    RationalMatrixDifferential (fun t ↦ rescale w (X t)) := by
  obtain ⟨W,aW,mW,d,b,hd⟩ := hX
  letI := d
  refine ⟨W,aW,mW,d,b.unitsSMul w⁻¹,?_⟩
  intro t
  ext i j
  dsimp only
  rw [← hd t]
  simp only [rescale_apply,LinearMap.toMatrix_apply,
    Basis.repr_unitsSMul,Basis.unitsSMul_apply,Pi.inv_apply,inv_inv,
    Units.smul_def,map_smul,Finsupp.smul_apply,
    smul_eq_mul,ratio,div_eq_mul_inv,Units.val_mul]
  ring

include hB in
theorem rational_basis_columns [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : A →ₐc[ℂ] B) (d : TauCeti.Comodule ℂ A V) (e : Basis J ℂ V)
    (u : Fin n → J) (hu : Function.Injective u)
    (X : 𝔨 → Matrix J J ℂ)
    (hd : letI := d
          ∀ t, LinearMap.toMatrix e e (lieAction (B := A) V (coordinateTangentMap r t)) = X t)
    (hs : ∀ t i j, X t i (u j) ≠ 0 → i ∈ Set.range u) :
    RationalMatrixDifferential (fun t ↦ (X t).submatrix u u) := by
  letI := corestrictRationalComodule r.toCoalgHom d
  refine rational_matrix_columns hB hb (fun i ↦ e (u i))
    (e.linearIndependent.comp u hu) _ ?_
  intro t j
  have ht : lieAction (B := B) V t (e (u j)) =
      LinearMap.tensorComponent (tangentFunctional A (coordinateTangentMap r t))
        (d.coact (e (u j))) := by
    rw [coordinateTangentMap_functional]
    exact corestrict_coactComponent r.toCoalgHom d (tangentFunctional B t) _
  rw [ht]
  apply e.repr.injective
  ext i
  have he : e.repr (LinearMap.tensorComponent (tangentFunctional A (coordinateTangentMap r t))
      (d.coact (e (u j)))) i = X t i (u j) := by
    letI := d
    rw [← hd t,LinearMap.toMatrix_apply]
    rfl
  rw [he]
  change X t i (u j) = (e.coord i) (∑ k, X t (u k) (u j) • e (u k))
  rw [map_sum]
  by_cases hi : i ∈ Set.range u
  · obtain ⟨k,rfl⟩ := hi
    simp [Basis.coord_apply,Finsupp.single_apply,hu.eq_iff]
  rw [show X t i (u j) = 0 from not_not.mp (fun h ↦ hi (hs t i j h))]
  symm
  apply Finset.sum_eq_zero
  intro l _
  have hn : u l ≠ i := fun h ↦ hi ⟨l,h⟩
  simp [Basis.coord_apply,Finsupp.single_apply,hn,Ne.symm hn]

end ClassicalFPP.CompactFactor
