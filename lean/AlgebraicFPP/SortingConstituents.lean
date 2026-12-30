import SharedGK.Modules.Basic
import AlgebraicFPP.SortingIsometry
import AlgebraicFPP.SortingCompactPicture
import AlgebraicFPP.DeformationNormalizedForms
import AlgebraicFPP.DeformationQuotient
import ClassicalFPP.SectionThreeSelectedQuotientForm

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

set_option maxHeartbeats 1400000 in
/-- Lemma 3.11. A normalized change of parabolic on the regular set
gives an isometry of the selected constituents at a point of its closure.
Both actions are affine in their respective compact pictures. -/
theorem sorting_constituents
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (μ : CompactType A₀) (S S' : ClassicalFPP.Representations.{0} P)
    (J J' : HC.{0} R.pair)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (H' : (inCoordinates (P := P) R J').InvariantHermitianForm γ)
    (hJ : Simple J) (hJ' : Simple J') (h : GK.IsSubquotient J.obj S)
    (h' : GK.IsSubquotient J'.obj S') (hH : H.toForm.SeparatingLeft) (hH' : H'.toForm.SeparatingLeft)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) = 1)
    (hm' : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S'.coaction)) = 1)
    (j : IntertwiningMap (krep μ.action) (krep S.coaction))
    (j' : IntertwiningMap (krep μ.action) (krep S'.coaction))
    (hj : j ≠ 0) (hj' : j' ≠ 0)
    (i : IntertwiningMap (krep μ.action) (krep (inCoordinates R J).coaction))
    (i' : IntertwiningMap (krep μ.action) (krep (inCoordinates R J').coaction))
    (hi : i ≠ 0) (hi' : i' ≠ 0)
    (he : ∀ u v, H.toForm (i u) (i v) = H'.toForm (i' u) (i' v))
    {T : Type} [TopologicalSpace T] (regular : Set T) (t₀ : T) (ht₀ : t₀ ∈ closure regular)
    (r r' : T → ℝ) (hr : ContinuousAt r t₀) (hr' : ContinuousAt r' t₀)
    (α : T → g →ₗ⁅ℂ⁆ Module.End ℂ S.V) (α' : T → g →ₗ⁅ℂ⁆ Module.End ℂ S'.V)
    (hα : α t₀ = S.action) (hα' : α' t₀ = S'.action)
    (a b : g → Module.End ℂ S.V) (a' b' : g → Module.End ℂ S'.V)
    (ha : ∀ t X, α t X = a X + (r t : ℂ) • b X)
    (ha' : ∀ t X, α' t X = a' X + (r' t : ℂ) • b' X)
    (f : ∀ t, t ∈ regular → IntertwiningMap (krep S.coaction) (krep S'.coaction))
    (hf : ∀ t ht X x, f t ht (α t X x) = α' t X (f t ht x))
    (hU : ∀ t ht u, f t ht (j u) = j' u) :
    ∃ e : J.obj.V ≃ₗ[ℂ] J'.obj.V, (∀ u, e (i u) = i' u) ∧
      (∀ x y, H.toForm x y = H'.toForm (e x) (e y)) ∧
      (∀ X x, e (J.obj.lieAction X x) = J'.obj.lieAction X (e x)) ∧
      ∀ k x, e ((krep (inCoordinates R J).coaction) k x) =
        (krep (inCoordinates R J').coaction) k (e x) := by
  let ε := K.complexPoints
  have hε : SeparatingPointFamily fun k ↦ (ε k).ofConv := K.separating
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let Y := inCoordinates R J
  let Z := inCoordinates R J'
  letI : IsIrreducible (krep μ.action) := restriction_irreducible ε hε μ.action μ.simple
  letI : IsSemisimpleRepresentation (krep S.coaction) :=
    restriction_semisimple ε hε K.linearlyReductive S.coaction
  letI : IsSimpleModule (jointActionAlgebra (krep Y.coaction) Y.action) Y.V :=
    isSimpleModule_of_irreducible_pair Y ε hε ((inCoordinates_simple R J).mp hJ)
  letI : IsSimpleModule (jointActionAlgebra (krep Z.coaction) Z.action) Z.V :=
    isSimpleModule_of_irreducible_pair Z ε hε ((inCoordinates_simple R J').mp hJ')
  obtain ⟨bμ,hsμ,hiμ,hpμ⟩ := exists_positive_invariant_form_of_compactPoints ε K.regular μ.action
  obtain ⟨Q,hQ,hπ⟩ := sorting_normalized_quotient K S J h μ j hj hm i
  obtain ⟨Q',hQ',hπ'⟩ := sorting_normalized_quotient K S' J' h' μ j' hj' hm' i'
  have hn : ∃ u, Q (j u) ≠ 0 := by
    obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp hi
    exact ⟨u,by rw [hQ]; exact hu⟩
  have hn' : ∃ u, Q' (j' u) ≠ 0 := by
    obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp hi'
    exact ⟨u,by rw [hQ']; exact hu⟩
  obtain ⟨e,hu,hb,hg,hk⟩ := sorting_isometry_at_equality j j' hm hj bμ hsμ hpμ hiμ
    regular t₀ ht₀ r r' hr hr' (fun t ↦ lift ℂ (α t)) (fun t ↦ lift ℂ (α' t)) a b a' b'
    (fun t X ↦ (lift_ι_apply _ _ _).trans (ha t X))
    (fun t X ↦ (lift_ι_apply _ _ _).trans (ha' t X))
    f (fun t ht ↦ intertwines_enveloping_lift (α t) (α' t) (f t ht).toLinearMap (hf t ht))
    hU Y.action Z.action (fun k X ↦ (krep P.adjoint) k X)
    (fun k X x ↦ Y.atPoint_action (ε k).ofConv X x)
    (fun k X x ↦ Z.atPoint_action (ε k).ofConv X x)
    Q Q' hn hn' (by rw [hα]; exact hπ) (by rw [hα']; exact hπ')
    H.toForm H'.toForm hH hH'
    (compact_invariant_on_constituent K J H hreal)
    (compact_invariant_on_constituent K J' H' hreal)
    (complexEnvelopingAdjoint g₀) (adjoint_on_constituent J H hconj)
    (adjoint_on_constituent J' H' hconj) (by intro u v; rw [hQ,hQ,hQ',hQ',he])
  exact ⟨e,fun u ↦ by rw [← hQ,← hQ',hu],hb,hg,hk⟩

end ClassicalFPP.SectionThree
