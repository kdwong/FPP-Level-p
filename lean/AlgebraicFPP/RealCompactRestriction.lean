import SharedGK.Modules.Basic
import AlgebraicFPP.RealRegularSections

/-! Restriction of a full compact picture to a subgroup of index two. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 370000
set_option maxRecDepth 2600

namespace ClassicalFPP.ABPTV
variable {K J M V : Type} [Group K] [Group J] [Group M] [AddCommGroup V] [Module ℂ V]
    {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : HarishChandraPair K g} {Q : HarishChandraPair J l}
    (j : M →* J) (σ : Representation ℂ M V)

/-- The compact picture of full ordinary induction. Evaluation identifies
the module with the finite regular sections satisfying covariance on the left. -/
structure CompactPicture (Y : GK.{0} Q) (e : Y.V →ₗ[ℂ] V) : Prop where
  covariance : ∀ m v, e (Y.compactAction (j m) v) = σ m (e v)
  separates : ∀ v w, (∀ a, e (Y.compactAction a v) = e (Y.compactAction a w)) → v = w
  realizes : ∀ F : J → V, FiniteSection Q.group F →
    (∀ m a, F (j m * a) = σ m (F a)) → ∃ v, ∀ a, e (Y.compactAction a v) = F a

namespace ReflectionPair
variable (C : ReflectionPair P Q) {j σ} {Y : GK.{0} Q} {e : Y.V →ₗ[ℂ] V}
    {W S : GK.{0} P} (a : Representation.IntertwiningMap W.compactAction
      (Y.compactAction.comp C.i))

theorem separates_restriction (h : CompactPicture j σ Y e)
    (hn : ∃ m, C.cosets.det (j m) = -1) (ha : Function.Injective a)
    (x y : W.V)
    (he : ∀ k, (e.comp a.toLinearMap) (W.compactAction k x) =
      (e.comp a.toLinearMap) (W.compactAction k y)) : x = y := by
  apply ha
  apply C.cosets.separates_on_component j σ hn Y.compactAction e h.covariance h.separates
  intro k
  have hg (v : W.V) : a (W.compactAction k v) = Y.compactAction (C.i k) (a v) :=
    a.isIntertwining _ _ k v
  rw [← hg,← hg]
  exact he k

/-- An intertwining map obtained by restricting evaluation is onto.
The source has the full compact picture. In the target one needs only
the covariance on the intersection and separation of evaluations. -/
theorem onto_restriction (h : CompactPicture j σ Y e)
    (hn : ∃ m, C.cosets.det (j m) = -1) (ha : Function.Surjective a)
    (f : S.V →ₗ[ℂ] V)
    (hc : ∀ m k, j m = C.i k → ∀ v, f (S.compactAction k v) = σ m (f v))
    (hs : ∀ x y, (∀ k, f (S.compactAction k x) = f (S.compactAction k y)) → x = y)
    (t : W ⟶ S) (he : f.comp (GK.linear t) = e.comp a.toLinearMap) :
    Function.Surjective (GK.linear t) := by
  intro v
  have cov : ReflectionCosets.CovariantOn j σ C.i (fun k ↦ f (S.compactAction k v)) := by
    intro m b d hb
    have eq : j m = C.i (b * d⁻¹) := by rw [map_mul,map_inv,hb,mul_inv_cancel_right]
    have he' := hc _ _ eq (S.compactAction d v)
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right] at he'
    exact he'
  obtain ⟨F,hF,hcF,hr⟩ := C.finite_extension j σ hn _ (finite_evaluated_orbit S f v) cov
  obtain ⟨y,hy⟩ := h.realizes F hF hcF
  obtain ⟨w,rfl⟩ := ha y
  refine ⟨w,hs _ _ (fun k ↦ ?_)⟩
  have hg : a (W.compactAction k w) = Y.compactAction (C.i k) (a w) :=
    a.isIntertwining _ _ k w
  rw [← GK.group]
  exact (LinearMap.congr_fun he _).trans ((congrArg e hg).trans ((hy _).trans (hr k)))

#print axioms onto_restriction
end ReflectionPair
end ClassicalFPP.ABPTV
