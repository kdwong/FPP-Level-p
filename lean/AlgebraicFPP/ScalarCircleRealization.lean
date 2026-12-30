import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleInduction
import AlgebraicFPP.ScalarCircleNonzero
import ClassicalFPP.SectionTenAdditive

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

variable {K' J' : Type} [Group K'] [Group J']
  {M : HarishChandraPair K' g} {N : HarishChandraPair J' l}
  (B : DeterminantPair M N n) (r : H.CompactMap M) (s : Q.CompactMap N)
  (he : ∀ k t, s.hom (D.q (k,t)) = B.q (r.hom k,t))
  (hp : ∀ x, B.p x = D.p x) (hd : ∀ x, B.d x = D.d x)


include he hp hd in
/-- A realization whose degree-a part is a simple nonzero module
descends along with its inducing datum. In particular the degree of the
inducing module is forced by the realization. -/
theorem descend (a i : ℕ)
    (X : GK.{0} M) [Simple X] (Z : HC.{0} (D.stable b).pair) (hs : Simple Z)
    (e : X ≅ (B.down a).obj ((s.rightCohomologicalInduction (D.projection π) i).obj Z.obj)) :
    ∃ W : HC.{0} b.pair, Simple W ∧
      W.obj = (D.restrict b).inclusion.restrict.obj Z.obj ∧
      Nonempty (X ≅ (r.rightCohomologicalInduction π i).obj W.obj) := by
  let T := r.rightCohomologicalInduction π i
  let Y := ((D.restrict b).down a).obj Z.obj
  let j : X ≅ T.obj Y := e ≪≫ (D.induction π B r s he hp hd a i).app Z.obj
  have : Simple (T.obj Y) := Simple.of_iso j.symm
  have : π.normalizedInflation.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  have : (r.rightZuckerman i).Additive := SectionTen.derived_additive r.zuckerman i
  have : T.Additive := by
    unfold T HarishChandraPair.CompactMap.rightCohomologicalInduction
      HarishChandraPair.Stable.Projection.normalizedCoinduction
    infer_instance
  have hn : 𝟙 Y ≠ 0 := by
    intro hY
    apply id_nonzero (T.obj Y)
    rw [← T.map_id,hY,Functor.map_zero]
  obtain ⟨W,hW,hwe,⟨w⟩⟩ := (D.restrict b).simple_down a Z hs hn
  exact ⟨W,hW,hwe,⟨j ≪≫ T.mapIso w.symm⟩⟩

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
