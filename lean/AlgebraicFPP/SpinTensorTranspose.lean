import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPairedElement
import AlgebraicFPP.OrthogonalDualProjection

/-! Dual projection to the tensor of the two vector representations. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open private ClassicalFPP.SpinClifford.inverse_coordinate from ClassicalFPP.SpinCovariance

abbrev pairedBasis (n c : ℕ) : Basis (Fin n × Fin c) ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) :=
  (Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin c))

theorem pairedBasis_orthogonal (g : spinProduct n c) (u v : Fin n × Fin c) :
    (pairedBasis n c).coord v
      (((largeRow n c).tprod (smallRow n c)) g (pairedBasis n c u)) =
    (pairedBasis n c).coord u
      (((largeRow n c).tprod (smallRow n c)) g⁻¹ (pairedBasis n c v)) := by
  obtain ⟨a,i⟩ := u
  obtain ⟨b,k⟩ := v
  simp only [Basis.coord_apply, pairedBasis, Basis.tensorProduct_apply,
    Representation.tprod_apply, TensorProduct.map_tmul, Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr]
  exact congrArg₂ (fun x y : ℂ ↦ x • y) (ClassicalFPP.SpinClifford.inverse_coordinate g.2 k i) (ClassicalFPP.SpinClifford.inverse_coordinate g.1 b a)

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    {Ω : SpinPairMap n c K} {σ : Representation ℂ K V}
    (j : IntertwiningMap (Ω.large.tprod Ω.small) (σ.comp Ω.p))

def pairedTranspose :
    IntertwiningMap (σ.dual.comp Ω.p) (Ω.large.tprod Ω.small) :=
  orthogonalProjection (pairedBasis n c) j (by
    intro g u v
    rw [Ω.tensor_apply,Ω.tensor_apply,map_inv]
    exact pairedBasis_orthogonal _ _ _)

/-- Values of a functional on the paired matrix units determine the
tensor representing its restriction to the noncompact summand. -/
theorem pairedTranspose_diagonal (e : Fin c ↪ Fin n) (I : Finset (Fin c)) (ζ : Dual ℂ V)
    (hz : ∀ a i, ζ (j (Pi.basisFun ℂ (Fin n) a ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i)) =
      if i ∈ I ∧ e i = a then 1 else 0) :
    pairedTranspose j ζ =
      ∑ i ∈ I, Pi.basisFun ℂ (Fin n) (e i) ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i := by
  let b := pairedBasis n c
  have hb (a : Fin n) (i : Fin c) : b (a,i) =
      Pi.basisFun ℂ (Fin n) a ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i :=
    Basis.tensorProduct_apply _ _ _ _
  simp_rw [← hb]
  apply b.repr.injective
  apply Finsupp.ext
  rintro ⟨a,i⟩
  change b.coord (a,i) (transposeCoordinates b j ζ) =
    b.coord (a,i) (∑ k ∈ I, b (e k,k))
  rw [transposeCoordinates_apply, map_sum]
  rw [hb,hz]
  by_cases hi : i ∈ I
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hi,Basis.coord_apply,Finsupp.single_apply,eq_comm]
    · intro k _ hk
      simp [Basis.coord_apply,Finsupp.single_apply,hk,hk.symm]
  rw [if_neg (fun h ↦ hi h.1)]
  symm
  apply Finset.sum_eq_zero
  intro k hk
  have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
  simp [Basis.coord_apply,Finsupp.single_apply,hki,hki.symm]

end ClassicalFPP.SectionSeven.Axes
