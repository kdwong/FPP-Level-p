import SharedGK.Modules.Basic
import AlgebraicFPP.UnitTensorOrbit
import AlgebraicFPP.SpinTensorTranspose

/-! The simultaneous diagonal coordinates vanish on every compact
tangent at a paired basis tensor. -/
noncomputable section
open Module Representation TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}


open RationalComodule

theorem spin_axis_norm {d : ℕ} (g : compactSpin (Fin d)) (a : Fin d) :
    (∑ i, vectorRepresentation g (Pi.basisFun ℂ (Fin d) a) i *
      vectorRepresentation g (Pi.basisFun ℂ (Fin d) a) i) = 1 := by
  rw [vector_preserves_bilinear]
  simp [Pi.basisFun_apply,Pi.single_apply]

variable {B K V : Type} [CommRing B] [HopfAlgebra ℂ B] [Group K]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (a : TauCeti.Comodule ℂ B V) (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
  {Ω : SpinPairMap n c K}
  (j : IntertwiningMap (Ω.large.tprod Ω.small)
    (((pointRepresentation a).comp κ).comp Ω.p))
  (r : V →ₗ[ℂ] ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)))

local notation "b₀" => pairedBasis n c

theorem paired_tangent_zero (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hj : ∀ v, r (j v) = v)
    (e : Fin c ↪ Fin n) (m i : Fin c) (D : AlgebraicGroupLieAlgebra ℂ B) :
    (b₀).coord (e m,m)
      (r (LinearMap.tensorComponent (tangentFunctional B D) (a.coact (j ((b₀) (e i,i)))))) = 0 := by
  let ℓ := fun ij ↦ ((b₀).coord ij).comp r
  refine differential_unit_tensor a _ hκ ℓ (j ((b₀) (e i,i))) (e i) i ?_ ?_ D (e m) m
    e.injective.eq_iff
  · intro ij
    simp only [ℓ, LinearMap.comp_apply, hj, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases he : ij = (e i,i)
    · simp only [if_pos he, if_pos he.symm]
    · simp only [if_neg he, if_neg (Ne.symm he)]
  · intro k
    obtain ⟨g,rfl⟩ := Ω.onto k
    let u := Pi.basisFun ℂ (Fin n) (e i)
    let v := Pi.basisFun ℂ (Fin c) i
    refine ⟨vectorRepresentation (Ω.q g).1 u,vectorRepresentation (Ω.q g).2 v,
      spin_axis_norm _ _,spin_axis_norm _ _,?_⟩
    intro x y
    have he : atPoint (κ (Ω.p g)).ofConv a (j ((b₀) (e i,i))) =
        j (vectorRepresentation (Ω.q g).1 u ⊗ₜ[ℂ] vectorRepresentation (Ω.q g).2 v) := by
      refine (j.isIntertwining _ _ g ((b₀) (e i,i))).symm.trans ?_
      rw [pairedBasis,Basis.tensorProduct_apply,Representation.tprod_apply,
        TensorProduct.map_tmul]
      rfl
    rw [he,show ℓ (x,y) = ((b₀).coord (x,y)).comp r from rfl,LinearMap.comp_apply,hj]
    simp only [pairedBasis,Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply,
      Pi.basisFun_repr,smul_eq_mul,mul_comm]

end ClassicalFPP.SectionSeven.Axes
