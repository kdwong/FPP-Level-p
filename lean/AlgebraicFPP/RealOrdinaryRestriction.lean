import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrdinaryPoints

/-! The normalized ordinary restriction isomorphism of §9.3. -/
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

namespace NormalizedData
variable (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z

variable {J t M : Type} [Group J] [Group M] [LieRing t] [LieAlgebra ℂ t]
    {Q : HarishChandraPair J t}
    (C : ReflectionPair R.pair Q) (j : M →* J)
    (σ : Representation ℂ M Z.V)
    (s : (B →ₐ[ℂ] ℂ) → M)


/-- The identity component of the flag has the same normalizing trace.
The compact restriction intertwines the Lie actions via the projection
killing the positive scalar direction. It preserves evaluation at 1. -/
theorem ordinary_restriction_iso
    (hχ : (χ.value : B) = 1)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hn : ∃ m, C.cosets.det (j m) = -1)
    (hd : N.IntersectionPoints C j s)
    (hs : ∀ b z, σ (s b) z = atPoint b Z.coaction z)
    {Y : GK.{0} Q} (e : Y.V →ₗ[ℂ] Z.V) (h : CompactPicture j σ Y e)
    (hz : ∀ x, C.p x = 0 → Y.lieAction x = 0)
    (hl : ∀ (x : t) (X : N.parabolicData.parabolic), C.p x = X.val → ∀ y,
      e (Y.lieAction x y) = Z.action (N.parabolicData.projection X) (e y) +
        (N.halfDensity.differential X + χ.differential X) • e y) :
    ∃ a : Representation.IntertwiningMap (S).compactAction (Y.compactAction.comp C.i),
      Function.Bijective a ∧
      (∀ x v, a ((S).lieAction (C.p x) v) = Y.lieAction x (a v)) ∧
      ∀ v, e (a v) = (ev) v := by
  obtain ⟨W,a,ha,hea⟩ := C.exists_restriction Y hz
  have hk := N.evaluation_pullback Z C j σ s h hd hs (W := W) a
  have ht (X : N.parabolicData.parabolic) (v : W.V) :
      (e.comp a.toLinearMap) (W.lieAction X.val v) =
      Z.action (N.parabolicData.projection X) ((e.comp a.toLinearMap) v) +
        (N.halfDensity.differential X + χ.differential X) • (e.comp a.toLinearMap) v := by
    obtain ⟨x,hx⟩ := C.surjective X.val
    change e (a (W.lieAction X.val v)) = _
    exact (congrArg e ((congrArg (fun z ↦ a (W.lieAction z v)) hx.symm).trans
      (hea x v))).trans (hl x X hx (a v))
  obtain ⟨i,hi,he⟩ := N.embedding_of_evaluation χ Z hP hχ W (e.comp a.toLinearMap)
    hk ht (C.separates_restriction a h hn ha.injective)
  have hu := C.onto_restriction a h hn ha.surjective (ev)
    (N.evaluation_covariant χ Z hP C j σ s hχ hd hs)
    (N.translates_separate χ Z hP hspan) i he
  letI : Mono i := hi
  letI : Epi i := GK.epi_of_surjective i hu
  letI : IsIso i := isIso_of_mono_of_epi i
  let b : Representation.IntertwiningMap (S).compactAction (Y.compactAction.comp C.i) :=
    ⟨a.toLinearMap.comp (GK.linear (inv i)),fun k ↦ by
      ext v
      exact (congrArg a (GK.group (inv i) k v)).trans
        (a.isIntertwining _ _ k (GK.linear (inv i) v))⟩
  refine ⟨b,ha.comp ⟨GK.injective (inv i),GK.surjective (inv i)⟩,?_,?_⟩
  · intro x v
    exact (congrArg a (GK.lie (inv i) (C.p x) v)).trans (hea x _)
  intro v
  have hi' : GK.linear i (GK.linear (inv i) v) = v := by
    change GK.linear (inv i ≫ i) v = v
    rw [IsIso.inv_hom_id]
    rfl
  exact (LinearMap.congr_fun he (GK.linear (inv i) v)).symm.trans (congrArg (ev) hi')

#print axioms ordinary_restriction_iso
end NormalizedData
end ClassicalFPP.OrdinaryInduction
