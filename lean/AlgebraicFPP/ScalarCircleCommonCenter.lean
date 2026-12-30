import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCirclePair

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]


namespace ScalarCircle

namespace DeterminantPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  (D : DeterminantPair H Q n)

/-- The scalar matrices of determinant one form the intersection of the
scalar torus with the smaller group. -/
def root (t : rootsOfUnity n ℂ) : K :=
  (D.det.det_one (D.q (1,t.val)) ((D.det.degree 1 t.val).trans t.property)).choose

theorem root_eq (t : rootsOfUnity n ℂ) : D.q (D.root t,1) = D.q (1,t.val) :=
  (D.det.det_one (D.q (1,t.val)) ((D.det.degree 1 t.val).trans t.property)).choose_spec

theorem root_mul (t u : rootsOfUnity n ℂ) : D.root (t*u) = D.root t * D.root u := by
  apply D.det.injective
  change D.q (D.root (t*u),1) = D.q (D.root t * D.root u,1)
  have hm (k k' : K) : D.q (k*k',1) = D.q (k,1) * D.q (k',1) := by
    rw [← map_mul]
    simp
  rw [hm,D.root_eq,D.root_eq,D.root_eq,← map_mul]
  simp

def finiteCenter : CentralFamily H (rootsOfUnity n ℂ) where
  point := D.root
  central t k := by
    apply D.det.injective
    change D.q (D.root t * k,1) = D.q (k * D.root t,1)
    have hm (k k' : K) : D.q (k*k',1) = D.q (k,1) * D.q (k',1) := by
      rw [← map_mul]
      simp
    rw [hm,hm,D.root_eq,← map_mul,← map_mul]
    simp
  adjoint t x := by
    obtain ⟨y,rfl⟩ := D.split.onto x
    rw [← D.adj (D.root t) 1 y,D.root_eq,D.adj,map_one]
    rfl

theorem kernel_root (k : K) (t : ℂˣ) (h : D.q (k,t) = 1) :
    ∃ z : rootsOfUnity n ℂ, z.val = t⁻¹ ∧ k = D.root z := by
  have ht : t ^ n = 1 := by rw [← D.det.degree k t,h,map_one]
  let z : rootsOfUnity n ℂ := ⟨t⁻¹,by
    change (t⁻¹)^n = 1
    rw [inv_pow,ht,inv_one]⟩
  refine ⟨z,rfl,D.det.injective ?_⟩
  change D.q (k,1) = D.q (D.root z,1)
  rw [D.root_eq]
  have hx : (k,(1 : ℂˣ)) = (k,t) * (1,t⁻¹) := by simp
  rw [hx,map_mul,h,one_mul]

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
