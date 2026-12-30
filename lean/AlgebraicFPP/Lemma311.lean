import SharedGK.Modules.Basic
import AlgebraicFPP.SortingConstituents
import AlgebraicFPP.SortingIsotypic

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

/-- Lemma 3.11. The multiplicity of every compact type and the positive
and negative indices on its space of copies are independent of the order,
including at an equality of exponents. -/
theorem lemma311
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
    (hU : ∀ t ht u, f t ht (j u) = j' u)
    (τ : CompactType A₀) :
    Module.finrank ℂ (IntertwiningMap (R.action τ.action) J.obj.compactAction) =
      Module.finrank ℂ (IntertwiningMap (R.action τ.action) J'.obj.compactAction) ∧
    Module.finrank ℂ (τ.isotypic (inCoordinates R J).coaction) =
      Module.finrank ℂ (τ.isotypic (inCoordinates R J').coaction) ∧
    ∀ m m', IsMultiplicityForm (IntertwiningMap.toLinearMapl (R.action τ.action)
      J.obj.compactAction) H.toForm m →
      IsMultiplicityForm (IntertwiningMap.toLinearMapl (R.action τ.action)
        J'.obj.compactAction) H'.toForm m' → inertia m ⊤ = inertia m' ⊤ := by
  obtain ⟨e,_,hform,hlie,hcompact⟩ := sorting_constituents K hreal hconj μ S S' J J' H H'
    hJ hJ' h h' hH hH' hm hm' j j' hj hj' i i' hi hi' he regular t₀ ht₀
    r r' hr hr' α α' hα hα' a b a' b' ha ha' f hf hU
  exact sorting_signature_of_isometry K J J' H H' e hform hlie hcompact τ

end ClassicalFPP.SectionThree
