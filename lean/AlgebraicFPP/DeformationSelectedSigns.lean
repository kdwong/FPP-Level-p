import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationConstituents
import AlgebraicFPP.DeformationNormalizedForms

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

set_option cleanup.letToHave false in
set_option maxHeartbeats 1900000 in
/-- The sign argument of Theorem 3.12 for irreducible constituents.
Only the copy of the lowest compact type must survive. In particular
the family may have reducible members and the distinguished constituent
need not be a quotient of the full induced module. -/
theorem signs_of_subquotient_family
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
    (hH : ∀ t, (H t).toForm.Nondegenerate)
    (hpos : ∀ t (u : (J t).obj.V), u ∈ μ.isotypic (inCoordinates R (J t)).coaction →
      u ≠ 0 → 0 < ((H t).toForm u u).re)
    (Y : g₀) (u : μ.isotypic S₀.coaction) (v : τ.isotypic S₀.coaction)
    (hSym : ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y))
    (hne : H₀ v.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    (d : ℕ) (hd : ∀ t, FiniteDimensional ℂ (τ.isotypic (inCoordinates R (J t)).coaction) ∧
      Module.finrank ℂ (τ.isotypic (inCoordinates R (J t)).coaction) = d) :
    (∃ a ∈ μ.isotypic (inCoordinates R (J zeroRay)).coaction, 0 < ((H zeroRay).toForm a a).re) ∧
    ∃ b ∈ τ.isotypic (inCoordinates R (J zeroRay)).coaction, ((H zeroRay).toForm b b).re < 0 := by
  let ε := K.complexPoints
  have hε : SeparatingPointFamily fun k ↦ (ε k).ofConv := K.separating
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hred : IsLinearlyReductive.{0} A := K.linearlyReductive
  let X (t : Ray) : ClassicalFPP.Representations.{0} P := inCoordinates R (J t)
  let kV := krep S₀.coaction
  let κ (t : Ray) := krep (X t).coaction
  let δ := krep μ.action
  let θ := krep τ.action
  letI : IsSemisimpleRepresentation kV := restriction_semisimple ε hε hred S₀.coaction
  letI : ∀ t, IsSemisimpleRepresentation (κ t) :=
    fun t ↦ restriction_semisimple ε hε hred (X t).coaction
  letI : IsIrreducible δ := restriction_irreducible ε hε μ.action μ.simple
  letI : IsIrreducible θ := restriction_irreducible ε hε τ.action τ.simple
  obtain ⟨bμ,hsμ,hiμ,hpμ⟩ := exists_positive_invariant_form_of_compactPoints ε K.regular μ.action
  obtain ⟨bτ,hsτ,hiτ,hpτ⟩ := exists_positive_invariant_form_of_compactPoints ε K.regular τ.action
  let α (t : Ray) := (F t).symm.lieConj.toLieHom.comp (S t).action
  let ρ (t : Ray) := lift ℂ (α t)
  have hα (t : Ray) (X : g) (x : S₀.V) : α t X x = S₀.action X x + (t.val : ℂ) • Δ X x := by
    change (F t).symm ((S t).action X (F t x)) = _
    rw [ha, LinearEquiv.symm_apply_apply]
  have hρ (t : Ray) (X : g) :
      ρ t (ι ℂ X) = S₀.action X + (t.val : ℂ) • Δ X := by
    rw [show ρ t = lift ℂ (α t) from rfl, lift_ι_apply]
    exact LinearMap.ext (hα t X)

  choose N q h using fun t ↦ selected_compact_copy ε hε hred S₀ (S t) (J t)
    (F t) (hF t) (hsub t) μ hm (hμ t)
  choose hN hq using fun t ↦ (h t).2.1
  choose hj hsurvive using fun t ↦ (h t).2.2
  have hocc (t : Ray) : Occurs δ (κ t) :=
    (compactType_occurs_iff_point_occurs ε hε μ (X t).coaction).mp (hμ t)
  have hp (t : Ray) (x : isotypic δ kV) (hx : x ≠ 0) :
      0 < ((H t).toForm (q t ⟨x,hj t x.property⟩) (q t ⟨x,hj t x.property⟩)).re :=
    hpos t _ (hsurvive t x hx).1 (hsurvive t x hx).2
  have hd' (t : Ray) : FiniteDimensional ℂ (isotypic θ (κ t)) ∧
      Module.finrank ℂ (isotypic θ (κ t)) = d := by
    rw [← compactType_isotypic_eq_point_isotypic ε hε τ (X t).coaction]
    exact hd t
  have hu := compactType_isotypic_eq_point_isotypic ε hε μ S₀.coaction
  have hv := compactType_isotypic_eq_point_isotypic ε hε τ S₀.coaction
  obtain ⟨⟨a,ha'⟩,b,hb⟩ := algebraic_compact_deformation_witnesses_of_constant_dimension
    kV δ θ hm H₀ hs₀ hp₀ hk₀ bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ S₀.action.toLinearMap Δ hρ
    (krep P.adjoint) κ (fun t ↦ (X t).action)
    (fun t ↦ isSimpleModule_of_irreducible_pair (X t) ε hε ((inCoordinates_simple R _).mp (hJ t)))
    (fun t k Y x ↦ (X t).atPoint_action (ε k).ofConv Y x)
    N q (fun t ↦ (h t).1) hocc (fun t v ↦ hj t v.property) hN hq
    (fun t ↦ (H t).toForm) (fun t ↦ (H t).hermitian) (fun t ↦ (hH t).1)
    (fun t ↦ compact_invariant_on_constituent K (J t) (H t) hreal)
    (fun t ↦ adjoint_on_constituent (J t) (H t) hconj) hp Y
    ⟨u.val,hu ▸ u.property⟩ ⟨v.val,hv ▸ v.property⟩ hSym hne d hd'
  have ha₀ : a ≠ 0 := by
    intro he
    have hz : (⟨a.val,hj zeroRay a.property⟩ : (N zeroRay).toSubmodule) = 0 :=
      by subst a; rfl
    rw [hz,map_zero,map_zero] at ha'
    simp at ha'
  exact ⟨⟨_,(hsurvive zeroRay a ha₀).1,ha'⟩,
    ⟨b.val,(compactType_isotypic_eq_point_isotypic ε hε τ (X zeroRay).coaction).symm ▸ b.property,hb⟩⟩

end ClassicalFPP.SectionThree
