import SharedGK.Modules.Basic
import ClassicalFPP.SectionTenNormalized
import AlgebraicFPP.ScalarCircleInflation
import AlgebraicFPP.ScalarCircleCoinduction
import AlgebraicFPP.ScalarCircleZuckerman
import SharedGK.DerivedFunctors.RightDerived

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

variable [NeZero n] {U V : LieSubalgebra ℂ g}

variable {h : H.Stable U} {b : H.Stable V} (π : h.Projection b)

open private ClassicalFPP.SectionTen.composeSquares from ClassicalFPP.SectionTenNormalized

/-- The normalized coinduced module is compatible with scalar restriction. -/
def normalized (a : ℕ) :
    (D.projection π).normalizedCoinduction ⋙ D.down a ≅
      (D.restrict b).down a ⋙ π.normalizedCoinduction :=
  ClassicalFPP.SectionTen.composeSquares (D.inflation π a)
    (coinduction h (D.stable h) D (D.restrict h) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) a)

variable {K' J' : Type} [Group K'] [Group J']
  {M : HarishChandraPair K' g} {N : HarishChandraPair J' l}
  (B : DeterminantPair M N n) (r : H.CompactMap M) (s : Q.CompactMap N)
  (he : ∀ k t, s.hom (D.q (k,t)) = B.q (r.hom k,t))
  (hp : ∀ x, B.p x = D.p x) (hd : ∀ x, B.d x = D.d x)

/-- Passage from the scalar extension to the determinant-one subgroup
commutes with normalized cohomological induction in each degree. -/
def induction (a i : ℕ) :
    s.rightCohomologicalInduction (D.projection π) i ⋙ B.down a ≅
      (D.restrict b).down a ⋙ r.rightCohomologicalInduction π i :=
  ClassicalFPP.SectionTen.composeSquares (D.normalized π a) (derived B D r s he hp hd a i)

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
