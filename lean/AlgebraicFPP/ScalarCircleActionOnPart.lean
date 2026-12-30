import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleCommonCenter
import AlgebraicFPP.CentralCharacterExact
import AlgebraicFPP.ScalarCircleRational
import AlgebraicFPP.ScalarCircleAction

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

/-- Restriction of a scalar character to the finite intersection. -/
def rootWeight (n a : ℕ) (t : rootsOfUnity n ℂ) : ℂ := (t.val : ℂ)^a

theorem rootWeight_mul (n a : ℕ) (s t : rootsOfUnity n ℂ) :
    rootWeight n a (s*t) = rootWeight n a s * rootWeight n a t := by
  simp only [rootWeight,Subgroup.coe_mul,Units.val_mul,mul_pow]

theorem rootWeight_ne (n a : ℕ) (t : rootsOfUnity n ℂ) : rootWeight n a t ≠ 0 :=
  pow_ne_zero _ t.val.ne_zero

namespace DeterminantPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  (D : DeterminantPair H Q n)
variable [NeZero n] (a : ℕ)

abbrev source : GK.{0} H ⥤ GK.{0} H :=
  D.finiteCenter.functor (rootWeight n a)

/-- The common central character makes the tensor product with the
degree-a character trivial on the kernel of multiplication. -/
theorem kernel_trivial (X : GK.{0} H) (u : K × ℂˣ) (hu : D.q u = 1) :
    product ((D.source a).obj X).compactAction a u = 1 := by
  obtain ⟨k,t⟩ := u
  obtain ⟨z,hz,rfl⟩ := D.kernel_root k t hu
  apply LinearMap.ext
  intro v
  have hv : ((D.source a).obj X).compactAction (D.root z) v = rootWeight n a z • v :=
    D.finiteCenter.part_eigen (rootWeight n a) X z v
  change (t : ℂ)^a • ((D.source a).obj X).compactAction (D.root z) v = v
  rw [hv,rootWeight,hz,smul_smul,← mul_pow,← Units.val_mul,mul_inv_cancel,
    Units.val_one,one_pow,one_smul]

def action (X : GK.{0} H) : Representation ℂ J ((D.source a).obj X).V :=
  (descend D.q D.det.surjective (product ((D.source a).obj X).compactAction a)
    (D.kernel_trivial a X)).choose

theorem action_eq (X : GK.{0} H) (k : K) (t : ℂˣ) :
    D.action a X (D.q (k,t)) = (t : ℂ)^a • ((D.source a).obj X).compactAction k :=
  (descend D.q D.det.surjective (product ((D.source a).obj X).compactAction a)
    (D.kernel_trivial a X)).choose_spec (k,t)

theorem isGK (X : GK.{0} H) :
    IsGKModule Q (D.action a X) (differential D.p D.d ((D.source a).obj X).lieAction a) :=
  compatible D.q D.p D.d ((D.source a).obj X).compactAction ((D.source a).obj X).lieAction
    (D.action a X) a (D.action_eq a X) D.quotient D.tangents D.adj D.scalar
    ((D.source a).obj X).isGK

abbrev extension (X : GK.{0} H) : GK.{0} Q := ofActions (D.isGK a X)

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
