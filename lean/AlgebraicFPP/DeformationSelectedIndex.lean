import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationSelectedSigns
import AlgebraicFPP.DeformationMultiplicity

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

/-- Negativity on the compact multiplicity space at the initial point
of the ray, assuming constancy of the detecting isotypic dimension. -/
theorem negative_index_of_subquotient_family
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
    (H₀ : S₀.V →ₗ⋆[ℂ] S₀.V →ₗ[ℂ] ℂ) (hs₀ : H₀.IsSymm)
    (hp₀ : ∀ v, v ≠ 0 → 0 < (H₀ v v).re)
    (hk₀ : ∀ k x y, H₀ ((krep S₀.coaction) k x) ((krep S₀.coaction) k y) = H₀ x y)
    (H : ∀ t, (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ)
    (hpos : ∀ t (u : (J t).obj.V), u ∈ μ.isotypic (inCoordinates R (J t)).coaction →
      u ≠ 0 → 0 < ((H t).toForm u u).re)
    (Y : g₀) (u : μ.isotypic S₀.coaction) (v : τ.isotypic S₀.coaction)
    (hSym : ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y))
    (hne : H₀ v.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    (d : ℕ) (hd : ∀ t, FiniteDimensional ℂ (τ.isotypic (inCoordinates R (J t)).coaction) ∧
      Module.finrank ℂ (τ.isotypic (inCoordinates R (J t)).coaction) = d) :
    SectionNine.NegativeIndexAtLeast (H zeroRay).toForm (J zeroRay).obj.compactAction (R.action τ.action) 1 := by
  apply (SectionNine.compact_type_negative_index (J := J zeroRay) (R := R) K hreal
    (H zeroRay) τ).mpr
  have hH (t : Ray) := selected_nondegenerate (J t) (hJ t) μ (hμ t) (H t) (hpos t)
  exact (signs_of_subquotient_family K hreal hconj S₀ S J F hF Δ ha hJ hsub μ τ hμ hm H₀ hs₀ hp₀ hk₀
    H hH hpos Y u v hSym hne d hd).2

end ClassicalFPP.SectionThree
