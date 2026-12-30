import SharedGK.Modules.Basic
import SharedGK.Subquotients.SubquotientCriterion
import AlgebraicFPP.ReflectionPair

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups CategoryTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 410000
set_option maxRecDepth 2600
namespace ClassicalFPP.ABPTV
variable {K J g l : Type} [Group K] [Group J]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : HarishChandraPair K g} {Q : HarishChandraPair J l}

/-- Restriction of the quotient map followed by projection to a summand.
Surjectivity on the Lie algebras suffices for Lie equivariance. -/
theorem ReflectionPair.quotient_after_restriction (C : ReflectionPair P Q)
    {Y Z : GK.{0} Q} {W X : GK.{0} P} (p : Y ⟶ Z) (hp : Epi p)
    (a : Representation.IntertwiningMap W.compactAction (Y.compactAction.comp C.i))
    (ha : Function.Surjective a)
    (hla : ∀ x v, a (W.lieAction (C.p x) v) = Y.lieAction x (a v))
    (f : Representation.IntertwiningMap (Z.compactAction.comp C.i) X.compactAction)
    (hf : Function.Surjective f)
    (hlf : ∀ x v, f (Z.lieAction x v) = X.lieAction (C.p x) (f v)) :
    ∃ q : W ⟶ X, Epi q := by
  letI : Epi p := hp
  let L : W.V →ₗ[ℂ] X.V := f.toLinearMap.comp ((GK.linear p).comp a.toLinearMap)
  have hg (k : K) (v : W.V) : L (W.compactAction k v) = X.compactAction k (L v) := by
    have h₁ : a (W.compactAction k v) = Y.compactAction (C.i k) (a v) :=
      a.isIntertwining _ _ k v
    change f (GK.linear p (a _)) = X.compactAction k (f (GK.linear p (a v)))
    rw [h₁, GK.group]
    exact f.isIntertwining _ _ k _
  have hl (x : g) (v : W.V) : L (W.lieAction x v) = X.lieAction x (L v) := by
    obtain ⟨y,rfl⟩ := C.surjective x
    change f (GK.linear p (a _)) = X.lieAction (C.p y) (f (GK.linear p (a v)))
    rw [hla, GK.lie, hlf]
  let q : W ⟶ X := GK.ofLinear L hg hl
  exact ⟨q, GK.epi_of_surjective q (hf.comp ((GK.surjective p).comp ha))⟩

end ClassicalFPP.ABPTV

namespace Langlands.HarishChandra.GK
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}

/-- A quotient of a subquotient is again a subquotient. -/
theorem IsSubquotient.of_epi {W X S : GK.{0} P}
    (h : W.IsSubquotient S) (q : W ⟶ X) (hq : Epi q) : X.IsSubquotient S := by
  obtain ⟨M,i,p,hi,hp⟩ := h
  letI : Epi p := hp
  letI : Epi q := hq
  exact ⟨M,i,p ≫ q,hi,inferInstance⟩

end Langlands.HarishChandra.GK
