import AlgebraicFPP.FixedLine
import AlgebraicFPP.Coordinates
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Normalization of the invariant pairing on a spherical quotient. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

open RationalComodule Representation

/-- Semisimplicity of the compact action in the given ABPTV presentation. -/
theorem ABPTV.compact_semisimple
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (X : HC.{0} R.pair) :
    IsSemisimpleRepresentation X.obj.compactAction := by
  let c := (inCoordinates (P := P) R X).coaction
  have h : SeparatingPointFamily fun k ↦ (R.pointsEquiv k).ofConv := by
    intro a b he
    apply R.separates a b
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    exact he k
  have hc : R.action c = (pointRepresentation c).comp R.pointsEquiv.toMonoidHom := by
    apply MonoidHom.ext
    intro k
    exact LinearMap.ext (R.action_apply c k)
  rw [← inCoordinates_compact R X,hc]
  exact restriction_semisimple R.pointsEquiv.toMonoidHom h ha c

/-- The functional defined by a fixed vector in the first variable is
invariant in the second variable, even on the complex points. -/
theorem ABPTV.fixed_functional {γ : PairConjugation P} {J : HC.{0} R.pair}
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (u : J.obj.V) (hu : ∀ k, J.obj.compactAction k u = u)
    (k : R.K) (v : J.obj.V) : H.toForm u (J.obj.compactAction k v) = H.toForm u v := by
  let c := (inCoordinates (P := P) R J).coaction
  have hpoint (p : R.K) (w : J.obj.V) :
      atPoint (R.point p) c w = J.obj.compactAction p w := by
    rw [← R.action_apply,show R.action c = J.obj.compactAction from inCoordinates_compact R J]
  obtain ⟨p,hp⟩ := R.point_surjective (γ.coordinate.point (WithConv.toConv (R.point k))).ofConv
  have h := H.compactInvariant (WithConv.toConv (R.point k)) u v
  rw [← hp,hpoint,hu] at h
  exact (congrArg (H.toForm u) (hpoint k v).symm).trans h

/-- A functional invariant under the compact group and normalized on
the spherical vector agrees with the corresponding row of the quotient form. -/
theorem ABPTV.fixed_quotient_row
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) {γ : PairConjugation P} {X J : HC.{0} R.pair}
    (q : X ⟶ J) (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (u : X.obj.V) (hu : ∀ k, X.obj.compactAction k u = u)
    (hline : ∀ x : X.obj.V, (∀ k, X.obj.compactAction k x = x) → ∃ a : ℂ, x = a • u)
    (f : X.obj.V →ₗ[ℂ] ℂ)
    (hf : ∀ k v, f (X.obj.compactAction k v) = f v)
    (he : f u = H.toForm (GK.linear q.hom u) (GK.linear q.hom u)) (v : X.obj.V) :
    f v = H.toForm (GK.linear q.hom u) (GK.linear q.hom v) := by
  let := compact_semisimple R ha X
  have hq (k : R.K) : J.obj.compactAction k (GK.linear q.hom u) = GK.linear q.hom u := by
    rw [← GK.group,hu]
  let g := (H.toForm (GK.linear q.hom u)).comp (GK.linear q.hom)
  have hg (k : R.K) (x : X.obj.V) : g (X.obj.compactAction k x) = g x := by
    simp only [g,LinearMap.comp_apply,GK.group]
    exact fixed_functional R H _ hq k _
  exact DFunLike.congr_fun (invariant_functional_eq _ u hline f g hf hg he) v

end ClassicalFPP
