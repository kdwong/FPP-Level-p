import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationSortedImage
import AlgebraicFPP.DeformationSelectedIndex
import AlgebraicFPP.DeformationMovingTerm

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

/-- The residual conclusion of Theorem 3.12 once the standard image
has been identified on the two ordered compact multiplicity spaces.
The constituent in the original order may be a proper subquotient.
Injectivity of the complementary factor is needed only on the range
of the fixed internal operator. -/
theorem negative_index_of_sorted_ray
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (S₀ : ClassicalFPP.Representations.{0} P) (S : Ray → ClassicalFPP.Representations.{0} P)
    (J : Ray → HC.{0} R.pair) (F : ∀ t, S₀.V ≃ₗ[ℂ] (S t).V)
    (hF : ∀ t, (S t).coact.comp (F t).toLinearMap =
      ((F t).toLinearMap.rTensor A).comp S₀.coact)
    (Δ : g →ₗ[ℂ] Module.End ℂ S₀.V)
    (ha : ∀ t Y v, (S t).action Y (F t v) =
      F t (S₀.action Y v + (t.val : ℂ) • Δ Y v))
    (hJ : ∀ t, Simple (J t)) (hsub : ∀ t, GK.IsSubquotient (J t).obj (S t))
    (μ τ : CompactType A₀)
    (hμ : ∀ t, μ.Occurs (inCoordinates R (J t)).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) = 1)
    (H : ∀ t, (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ)
    (hpos : ∀ t (u : (J t).obj.V), u ∈ μ.isotypic (inCoordinates R (J t)).coaction →
      u ≠ 0 → 0 < ((H t).toForm u u).re)
    {E : Type} [AddCommGroup E] [Module ℂ E] (ev : S₀.V →ₗ[ℂ] E)
    (hsep : ∀ v, (∀ k, ev ((krep S₀.coaction) k v) = 0) → v = 0)
    (z : Module.Dual ℂ g) (hz : ∀ X, z (γ.lie X) = star (z X))
    (he : ∀ Y v, ev (Δ Y v) = z Y • ev v)
    (j : IntertwiningMap (krep μ.action) (krep S₀.coaction))
    (hD4 : ∃ x : isotypic (krep τ.action) (Representation.tprod (krep P.adjoint) (krep μ.action)),
      TensorProduct.lift (z.smulRight (ev.comp j.toLinearMap)) x.val ≠ 0)
    {M L : Ray → Type*} [∀ t, AddCommGroup (M t)] [∀ t, Module ℂ (M t)]
    [∀ t, AddCommGroup (L t)] [∀ t, Module ℂ (L t)]
    {M' N L' : Type*} [AddCommGroup M'] [Module ℂ M']
    [AddCommGroup N] [Module ℂ N] [AddCommGroup L'] [Module ℂ L']
    (Astd : ∀ t, M t →ₗ[ℂ] L t) (B : M' →ₗ[ℂ] N) (C : Ray → N →ₗ[ℂ] L')
    (R₁ : ∀ t, M t ≃ₗ[ℂ] M') (R₂ : ∀ t, L t ≃ₗ[ℂ] L')
    (e : ∀ t, IntertwiningMap (krep τ.action) (krep (inCoordinates R (J t)).coaction)
      ≃ₗ[ℂ] (Astd t).range)
    (hA : ∀ t, (R₂ t).toLinearMap.comp (Astd t) =
      (C t).comp (B.comp (R₁ t).toLinearMap))
    (hinj : ∀ t, Set.InjOn (C t) B.range) :
    SectionNine.NegativeIndexAtLeast (H zeroRay).toForm (J zeroRay).obj.compactAction (R.action τ.action) 1 := by
  obtain ⟨H₀,hs₀,hp₀,hk₀,Y,u,v,hSym,hne⟩ :=
    moving_term_of_D4 K hreal hconj S₀ S F hF Δ ha ev hsep z hz he μ τ j hD4
  exact negative_index_of_subquotient_family K hreal hconj S₀ S J F hF Δ ha hJ hsub μ τ hμ hm H₀ hs₀ hp₀ hk₀
    H hpos Y u v hSym hne _
    (sorted_isotypic_dimension K J τ Astd B C R₁ R₂ e hA hinj)

end ClassicalFPP.SectionThree
