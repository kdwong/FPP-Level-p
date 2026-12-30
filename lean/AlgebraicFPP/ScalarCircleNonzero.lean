import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDown
import SharedGK.Subquotients.SubquotientCriterion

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
variable [NeZero n] (a : ℕ)

/-- If a scalar degree survives, simplicity forces the entire module to
have that degree. This argument does not require a regular infinitesimal
character or an a priori scalar action. -/
theorem degree_of_nonzero (X : GK.{0} Q) [Simple X]
    (hx : 𝟙 ((D.down a).obj X) ≠ 0) : HasDegree D.q a X := by
  let i := D.torus.inclusion (fun t ↦ (t : ℂ)^a) X
  have : Mono i := GK.mono_of_injective i
    (D.torus.inclusion_injective (fun t ↦ (t : ℂ)^a) X)
  have hi : i ≠ 0 := by
    intro he
    have h : 𝟙 ((D.homogeneous a).obj X) = 0 := by
      apply (cancel_mono i).mp
      rw [Category.id_comp,Limits.zero_comp,he]
    apply hx
    change 𝟙 (D.inclusion.restrict.obj ((D.homogeneous a).obj X)) = 0
    rw [← D.inclusion.restrict.map_id,h,Functor.map_zero]
  have : IsIso i := isIso_of_mono_of_nonzero hi
  intro t v
  obtain ⟨u,rfl⟩ := GK.surjective i v
  exact D.torus.eigen (fun z ↦ (z : ℂ)^a) X u t

/-- Once the degree is nonzero the inducing object restricts to a simple
Harish–Chandra module with that underlying restricted action. -/
theorem simple_down (X : HC.{0} Q) (hs : Simple X)
    (hx : 𝟙 ((D.down a).obj X.obj) ≠ 0) :
    ∃ W : HC.{0} H, Simple W ∧ W.obj = D.inclusion.restrict.obj X.obj ∧
      Nonempty (W.obj ≅ (D.down a).obj X.obj) := by
  have := (HC.simple_iff X).mp hs
  have hd := D.degree_of_nonzero a X.obj hx
  obtain ⟨W,hW,hw⟩ := restriction D.det D.split D.adj D.scalar D.tangent D.zero a X hs hd
  exact ⟨W,hW,hw,⟨eqToIso hw ≪≫ (D.downIso a X.obj hd).symm⟩⟩

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
