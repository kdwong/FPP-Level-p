import Mathlib.Analysis.Complex.Polynomial.Basic
import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRational
import AlgebraicFPP.SphericalStabilizerPoints

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
variable {K J : Type} [Group K] [Group J]
  (G : ComplexAffineGroup K) (F : ComplexAffineGroup J)
  (q : K × ℂˣ →* J)

/-- The determinant-one subgroup on complex points, deduced from
the single equation defining its coordinate ring. -/
theorem point_kernel (r : F.Coord →ₐc[ℂ] G.Coord)
    (hr : Function.Surjective r)
    (hri : ∀ k b, G.point k (r b) = F.point (q (k,1)) b)
    (δ : F.Coord) (hker : ∀ x, r x = 0 → ∃ b, x = (δ - 1) * b) :
    Function.Injective (fun k ↦ q (k,1)) ∧
      ∀ j, F.point j δ = 1 → ∃ k, q (k,1) = j := by
  constructor
  · intro k l hk
    apply G.point.injective
    apply AlgHom.ext
    intro x
    obtain ⟨b,rfl⟩ := hr x
    change q (k,1) = q (l,1) at hk
    rw [hri,hri,hk]
  intro j hj
  have hh : RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker (F.point j).toRingHom := by
    intro x hx
    obtain ⟨b,rfl⟩ := hker x hx
    change F.point j ((δ - 1) * b) = 0
    rw [map_mul,map_sub,hj,map_one,sub_self,zero_mul]
  let f := r.toAlgHom.liftOfSurjective hr (F.point j) hh
  obtain ⟨k,hk⟩ := G.point.surjective f
  refine ⟨k,F.point.injective ?_⟩
  apply AlgHom.ext
  intro b
  rw [← hri,hk]
  exact DFunLike.congr_fun (AlgHom.liftOfSurjective_comp r.toAlgHom hr (F.point j) hh) b

/-- Taking an n-th root of the determinant gives a factorization of
every complex point into a determinant-one point and a scalar. -/
theorem onto_of_determinant {n : ℕ} [NeZero n] (det : J →* ℂˣ)
    (hd : ∀ k t, det (q (k,t)) = t ^ n)
    (hk : ∀ j, det j = 1 → ∃ k, q (k,1) = j) :
    Function.Surjective q := by
  intro j
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (det j : ℂ) (NeZero.pos n)
  have hw0 : w ≠ 0 := by
    intro he
    rw [he,zero_pow (NeZero.ne n)] at hw
    exact (det j).ne_zero hw.symm
  let t : ℂˣ := Units.mk0 w hw0
  have ht : t ^ n = det j := Units.ext hw
  have hp : det (j * (q (1,t))⁻¹) = 1 := by
    rw [map_mul,map_inv,hd,ht,mul_inv_cancel]
  obtain ⟨k,hk'⟩ := hk _ hp
  refine ⟨(k,t),?_⟩
  rw [show (k,t) = (k,(1 : ℂˣ)) * ((1 : K),t) by simp,
    map_mul,hk',inv_mul_cancel_right]

end ABPTV.ScalarCircle
end ClassicalFPP
