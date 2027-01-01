import SharedGK.Modules.Basic
import AlgebraicFPP.RealCompactRestriction
import AlgebraicFPP.RealOrdinaryEmbedding
import ClassicalFPP.OrdinaryInductionAffineAction

/-! Ordinary induction on a finite-index subgroup. All maps below
commute with both the compact and the infinitesimal actions. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 3200
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [U : L.Presentation]


open ABPTV Langlands.RealCoveringGroups

theorem compact_point_formula (W : Representations.{0} P) (k : R.K) (x : W.V) :
    W.compactAction k x = atPoint (R.point k) W.coaction x :=
  (LinearMap.congr_fun (DFunLike.congr_fun W.action_coaction k) x).symm.trans
    (R.action_apply W.coaction k x)

namespace NormalizedData
variable (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z

theorem translates_separate
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (x y : (S).V)
    (h : ∀ k, (ev) ((S).compactAction k x) = (ev) ((S).compactAction k y)) :
    x = y := by
  apply sub_eq_zero.mp
  apply N.parameterEvaluation_separating_compact_translates hP Z hspan (MonoidHom.id _)
    (fun a b hab ↦ R.separates a b (fun p ↦ hab (WithConv.toConv p))) χ
  intro a
  change (ev) (atPoint a.ofConv (S).coaction (x-y)) = 0
  obtain ⟨k,hk⟩ := R.point_surjective a.ofConv
  rw [← hk,← compact_point_formula,map_sub,map_sub,h,sub_self]

variable {J t M : Type} [Group J] [Group M] [LieRing t] [LieAlgebra ℂ t]
    {Q : HarishChandraPair J t}
    (C : ReflectionPair R.pair Q) (j : M →* J)
    (σ : Representation ℂ M Z.V)
    (s : (B →ₐ[ℂ] ℂ) → M)

/-- The point diagram of the intersection of the inducing compact
group with the subgroup of index two. -/
def IntersectionPoints : Prop :=
  ∀ m k, j m = C.i k ↔ ∃ b : B →ₐ[ℂ] ℂ, s b = m ∧
    b.comp N.parabolicData.compact.coordinate.toAlgHom = R.point k

theorem evaluation_covariant (hχ : (χ.value : B) = 1)
    (hd : N.IntersectionPoints C j s)
    (hs : ∀ b z, σ (s b) z = atPoint b Z.coaction z)
    (m : M) (k : R.K) (he : j m = C.i k) (v : (S).V) :
    (ev) ((S).compactAction k v) = σ m ((ev) v) := by
  obtain ⟨b,rfl,hb⟩ := (hd m k).mp he
  rw [compact_point_formula,← hb,hs]
  exact (N.represents_graph χ Z hP hχ U.separates).1.1 b v

theorem evaluation_pullback {Y : GK.{0} Q} {e : Y.V →ₗ[ℂ] Z.V}
    (h : CompactPicture j σ Y e)
    (hd : N.IntersectionPoints C j s)
    (hs : ∀ b z, σ (s b) z = atPoint b Z.coaction z)
    {W : Representations.{0} P}
    (a : Representation.IntertwiningMap W.compactAction (Y.compactAction.comp C.i))
    (b : B →ₐ[ℂ] ℂ) (v : W.V) :
    (e.comp a.toLinearMap)
      (atPoint (b.comp N.parabolicData.compact.coordinate.toAlgHom) W.coaction v) =
        atPoint b Z.coaction ((e.comp a.toLinearMap) v) := by
  obtain ⟨k,hk⟩ := R.point_surjective (b.comp N.parabolicData.compact.coordinate.toAlgHom)
  have he := (hd (s b) k).mpr ⟨b,rfl,hk.symm⟩
  have hg : a (W.compactAction k v) = Y.compactAction (C.i k) (a v) :=
    a.isIntertwining _ _ k v
  rw [← hk,← compact_point_formula]
  change e (a _) = atPoint b Z.coaction (e (a v))
  rw [hg,← he,h.covariance,hs]

end NormalizedData
end ClassicalFPP.OrdinaryInduction
