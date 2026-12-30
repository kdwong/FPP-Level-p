import AlgebraicFPP.RationalMatrixColumns
import ClassicalFPP.CorestrictionTensor

/-! Restriction of a defining matrix representation to a stable coordinate subspace. -/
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

variable {m : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "e" => Pi.basisFun ℂ (Fin m)

include hB in
theorem rational_submatrix [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : A →ₐc[ℂ] B) (d : TauCeti.Comodule ℂ A (Fin m → ℂ))
    (u : Fin n → Fin m) (hu : Function.Injective u)
    (X : 𝔨 → Matrix (Fin m) (Fin m) ℂ)
    (hd : letI := d
          ∀ t i j, lieAction (B := A) (Fin m → ℂ) (coordinateTangentMap r t) ((e) j) i = X t i j)
    (hs : ∀ t i j, X t i (u j) ≠ 0 → i ∈ Set.range u) :
    RationalMatrixDifferential (fun t ↦ (X t).submatrix u u) := by
  letI := corestrictRationalComodule r.toCoalgHom d
  refine rational_matrix_columns hB hb (fun i ↦ (e) (u i))
    ((e).linearIndependent.comp u hu) _ ?_
  intro t j
  have ht : lieAction (B := B) (Fin m → ℂ) t ((e) (u j)) =
      LinearMap.tensorComponent (tangentFunctional A (coordinateTangentMap r t))
        (d.coact ((e) (u j))) := by
    rw [coordinateTangentMap_functional]
    exact corestrict_coactComponent r.toCoalgHom d (tangentFunctional B t) _
  rw [ht]
  ext i
  rw [Finset.sum_apply]
  refine (hd t i (u j)).trans ?_
  by_cases hi : i ∈ Set.range u
  · obtain ⟨k,rfl⟩ := hi
    rw [Finset.sum_eq_single k]
    · simp [Pi.basisFun_apply]
    · intro l _ hl
      simp [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm (hu.ne hl))]
    simp
  rw [show X t i (u j) = 0 from not_not.mp (fun h ↦ hi (hs t i j h))]
  symm
  apply Finset.sum_eq_zero
  intro l _
  have hn : i ≠ u l := fun h ↦ hi ⟨l,h.symm⟩
  simp [Pi.basisFun_apply,Pi.single_eq_of_ne hn]

end ClassicalFPP.CompactFactor
