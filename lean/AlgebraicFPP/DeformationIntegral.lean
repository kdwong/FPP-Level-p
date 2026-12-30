import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationDifferential
import ClassicalFPP.CompactAlgebraicCoefficientForm
import AlgebraicFPP.Symplectic.CompactHaar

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

open scoped ComplexConjugate InnerProductSpace

/-- Averaging the fibre form gives a positive reference form for which
the real deformation differential is symmetric. The inducing space need
not be finite dimensional. -/
theorem reference_form_for_ray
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
    (he : ∀ Y v, ev (Δ Y v) = z Y • ev v) :
    ∃ H : S₀.V →ₗ⋆[ℂ] S₀.V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v ≠ 0, 0 < (H v v).re) ∧
      (∀ k x y, H ((krep S₀.coaction) k x) ((krep S₀.coaction) k y) = H x y) ∧
      ∀ Y : g₀, ∀ x y, H (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y =
        H x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y) := by
  let δ := CoordinateConjugation.complexification A₀
  let p := K.complexPoints
  have hk (k : K.K) : δ.point (p k) = p k :=
    complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have hstar (k : K.K) (a : A) : (p k).ofConv (δ.equiv a) = conj ((p k).ofConv a) := by
    have h := congrArg (fun f : WithConv (A →ₐ[ℂ] ℂ) ↦ f.ofConv a) (hk k)
    change conj ((p k).ofConv (δ.equiv a)) = (p k).ofConv a at h
    exact (Complex.conj_conj _).symm.trans (congrArg conj h)
  obtain ⟨I,_,_,ht,hr,hp⟩ := CompactMultiplicity.exists_positive_compact_integral
    δ p K.regular K.separating hk
  let B := Module.Free.chooseBasis ℂ E
  obtain ⟨H,hs,hpos,hi,Λ,hH⟩ := exists_coordinate_compact_reference_form
    S₀.coaction ev B p K.separating hsep δ hstar I hr hp ht
  let b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
    ((finitelySupportedPairing (innerₛₗ ℂ)).comp B.repr.toLinearMap).compl₂ B.repr.toLinearMap
  have hcoef (x y : S₀.V) :
      H x y = Λ (fun k ↦ b (ev ((krep S₀.coaction) k x)) (ev ((krep S₀.coaction) k y))) :=
    hH x y
  refine ⟨H,hs,hpos,hi,?_⟩
  intro Y x y
  rw [hcoef,hcoef]
  apply congrArg Λ
  funext k
  have hm := moving_covariance K S₀ S F hF Δ ha k
  rw [hm,hm,he,he]
  simp only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, map_smul]
  rw [real_translated_direction K hreal hconj z hz Y k]
  rfl

end ClassicalFPP.SectionThree
