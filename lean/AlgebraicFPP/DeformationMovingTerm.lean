import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationIntegral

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

/-- The nonvanishing in (D4) gives a real direction detected by a
matrix coefficient of the differential. The functional z is extended
to the Lie algebra by projection onto the split component. -/
theorem moving_term_of_D4
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (S₀ : ClassicalFPP.Representations.{0} P) (S : Ray → ClassicalFPP.Representations.{0} P)
    (F : ∀ t, S₀.V ≃ₗ[ℂ] (S t).V)
    (hF : ∀ t, (S t).coact.comp (F t).toLinearMap =
      ((F t).toLinearMap.rTensor A).comp S₀.coact)
    (Δ : g →ₗ[ℂ] Module.End ℂ S₀.V)
    (ha : ∀ t Y v, (S t).action Y (F t v) =
      F t (S₀.action Y v + (t.val : ℂ) • Δ Y v))
    {E : Type} [AddCommGroup E] [Module ℂ E] (ev : S₀.V →ₗ[ℂ] E)
    (hsep : ∀ v, (∀ k, ev ((krep S₀.coaction) k v) = 0) → v = 0)
    (z : Module.Dual ℂ g) (hz : ∀ X, z (γ.lie X) = star (z X))
    (he : ∀ Y v, ev (Δ Y v) = z Y • ev v)
    (μ τ : CompactType A₀)
    (j : IntertwiningMap (krep μ.action) (krep S₀.coaction))
    (hD4 : ∃ x : isotypic (krep τ.action) (Representation.tprod (krep P.adjoint) (krep μ.action)),
      TensorProduct.lift (z.smulRight (ev.comp j.toLinearMap)) x.val ≠ 0) :
    ∃ H : S₀.V →ₗ⋆[ℂ] S₀.V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v ≠ 0, 0 < (H v v).re) ∧
      (∀ k x y, H ((krep S₀.coaction) k x) ((krep S₀.coaction) k y) = H x y) ∧
      ∃ (Y : g₀) (u : μ.isotypic S₀.coaction) (v : τ.isotypic S₀.coaction),
        (∀ x y, H (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y)) ∧
          H v.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0 := by
  let ε := K.complexPoints
  have hε : SeparatingPointFamily fun k ↦ (ε k).ofConv := K.separating
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hred : IsLinearlyReductive.{0} A := K.linearlyReductive
  let ρ := krep S₀.coaction
  let α := krep P.adjoint
  let θ := krep τ.action
  let δ := krep μ.action
  letI : IsSemisimpleRepresentation ρ := restriction_semisimple ε hε hred S₀.coaction
  letI : IsIrreducible θ := restriction_irreducible ε hε τ.action τ.simple
  obtain ⟨H,hs,hp,hi,hSym⟩ := reference_form_for_ray K hreal hconj S₀ S F hF Δ ha ev hsep z hz he
  obtain ⟨b,hsτ,hiτ,hpτ⟩ := exists_positive_invariant_form_of_compactPoints ε K.regular τ.action
  let T := algebraicCompactDirectionTensorMap ρ δ j α Δ (moving_covariance K S₀ S F hF Δ ha)
  have hΦ : ev.comp T.toLinearMap = TensorProduct.lift (z.smulRight (ev.comp j.toLinearMap)) := by
    apply TensorProduct.ext'
    intro X w
    exact he X (j w)
  obtain ⟨x,hx⟩ := hD4
  rw [← hΦ] at hx
  obtain ⟨Y,u,v,hne⟩ := exists_real_detecting_coefficient_of_evaluated_tensor
    θ α δ ρ j Δ T (fun _ _ ↦ rfl) ev ⟨x,hx⟩ b hsτ hpτ hiτ H hs hp hi
  have hu := compactType_isotypic_eq_point_isotypic ε hε μ S₀.coaction
  have hv := compactType_isotypic_eq_point_isotypic ε hε τ S₀.coaction
  exact ⟨H,hs,hp,hi,Y,⟨u.val,hu.symm ▸ u.property⟩,
    ⟨v.val,hv.symm ▸ v.property⟩,hSym Y,hne⟩

end ClassicalFPP.SectionThree
