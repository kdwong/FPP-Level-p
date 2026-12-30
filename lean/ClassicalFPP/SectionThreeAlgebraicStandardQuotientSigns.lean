import ClassicalFPP.RationalSemisimple
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeSelectedQuotientForm
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.InducedSesquilinear
import ClassicalFPP.PairHermitianDual
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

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

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "z" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

universe u

variable {A₀ g₀ K : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [Group K]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀

local notation "p" q:arg c:max => ((pointRepresentation c).comp q)


set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2800 in
/-- The algebraic deformation argument on the prescribed quotients.
The sources are identified in a fixed compact realization by the
given evaluation-preserving isomorphisms. -/
theorem algebraic_standardQuotient_signs
    {P : GKCoordinates A g} [P.Presentation] (ε : K →* WithConv (A →ₐ[ℂ] ℂ))
    {γ : PairConjugation P} : ∀
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hreal : ∀ k, γ.coordinate.point (ε k) = ε k)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (hred : IsLinearlyReductive.{u} A)
    (S₀ : ClassicalFPP.Representations.{u} P)
    (S J : Ray → ClassicalFPP.Representations.{u} P)
    (F : ∀ t, S₀.V ≃ₗ[ℂ] (S t).V)
    (hF : ∀ t, (S t).coact.comp (F t).toLinearMap =
      ((F t).toLinearMap.rTensor A).comp S₀.coact)
    (Δ : g →ₗ[ℂ] Module.End ℂ S₀.V)
    (ha : ∀ t Y v, (S t).action Y (F t v) =
      F t (S₀.action Y v + (t.val : ℂ) • Δ Y v))
    (q : ∀ t, S t ⟶ J t)
    (hq : ∀ t, Function.Surjective (Representations.linearMap (q t)))
    (hJ : ∀ t, (J t).IsIrreducible)
    (μ τ : CompactType A₀) (hμ : ∀ t, μ.Occurs (J t).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (p ε μ.action) (p ε S₀.coaction)) = 1)
    (H₀ : S₀.V →ₗ⋆[ℂ] S₀.V →ₗ[ℂ] ℂ) (hs₀ : H₀.IsSymm)
    (hp₀ : ∀ v, v ≠ 0 → 0 < (H₀ v v).re)
    (hk₀ : ∀ k x y, H₀ ((p ε S₀.coaction) k x) ((p ε S₀.coaction) k y) = H₀ x y)
    (bμ : (Fin μ.dim → ℂ) →ₗ⋆[ℂ] (Fin μ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hsμ : bμ.IsSymm) (hpμ : ∀ v, v ≠ 0 → 0 < (bμ v v).re)
    (hiμ : ∀ k x y, bμ ((p ε μ.action) k x) ((p ε μ.action) k y) = bμ x y)
    (bτ : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hsτ : bτ.IsSymm) (hpτ : ∀ v, v ≠ 0 → 0 < (bτ v v).re)
    (hiτ : ∀ k x y, bτ ((p ε τ.action) k x) ((p ε τ.action) k y) = bτ x y)
    (H : ∀ t, (J t).InvariantHermitianForm γ) (hH : ∀ t, (H t).toForm.Nondegenerate)
    (hpos : ∀ t (u : μ.isotypic S₀.coaction), u ≠ 0 →
      let v := Representations.linearMap (q t) (F t u.val)
      0 < ((H t).toForm v v).re)
    (Y : g₀) (u : μ.isotypic S₀.coaction) (v : τ.isotypic S₀.coaction)
    (hSym : ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y = H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) y))
    (hne : H₀ v.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0)
    (d : ℕ)
    (hd : ∀ t, FiniteDimensional ℂ (τ.isotypic (J t).coaction) ∧
      Module.finrank ℂ (τ.isotypic (J t).coaction) = d),
    ∃ u : μ.isotypic (J z).coaction, ∃ v : τ.isotypic (J z).coaction,
      0 < ((H z).toForm u.val u.val).re ∧ ((H z).toForm v.val v.val).re < 0 := by
  intro hε hreal hconj hred S₀ S J F hF Δ ha q hq hJ μ τ hμ hm
    H₀ hs₀ hp₀ hk₀ bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ H hH hpos Y u v hSym hne d hd
  let kV : Representation ℂ K S₀.V := p ε S₀.coaction
  let κ (t : Ray) : Representation ℂ K (J t).V := p ε (J t).coaction
  let δ : Representation ℂ K (Fin μ.dim → ℂ) := p ε μ.action
  let θ : Representation ℂ K (Fin τ.dim → ℂ) := p ε τ.action
  letI : IsSemisimpleRepresentation kV := restriction_semisimple ε hε hred S₀.coaction
  letI : ∀ t, IsSemisimpleRepresentation (κ t) :=
    fun t ↦ restriction_semisimple ε hε hred (J t).coaction
  letI : IsIrreducible δ := restriction_irreducible ε hε μ.action μ.simple
  letI : IsIrreducible θ := restriction_irreducible ε hε τ.action τ.simple
  let α (t : Ray) := (F t).symm.lieConj.toLieHom.comp (S t).action
  let ρ (t : Ray) := lift ℂ (α t)
  have hα (t : Ray) (X : g) (x : S₀.V) : α t X x = S₀.action X x + (t.val : ℂ) • Δ X x := by
    change (F t).symm ((S t).action X (F t x)) = _
    rw [ha, LinearEquiv.symm_apply_apply]
  have hρ (t : Ray) (X : g) :
      ρ t (ι ℂ X) = S₀.action X + (t.val : ℂ) • Δ X := by
    rw [show ρ t = lift ℂ (α t) from rfl, lift_ι_apply]
    exact LinearMap.ext (hα t X)
  let f (t : Ray) : kV.IntertwiningMap (p ε (S t).coaction) :=
    ⟨(F t).toLinearMap, fun k ↦ LinearMap.ext fun x ↦
      (atPoint_natural (ε k).ofConv (F t).toLinearMap (hF t).symm x).symm⟩
  let q₀ (t : Ray) := (Representations.restrictMorphism ε (q t)).comp (f t)
  let N : Ray → Subrepresentation kV := fun _ ↦ ⊤
  let q₁ (t : Ray) : (N t).toRepresentation.IntertwiningMap (κ t) :=
    ⟨(q₀ t).toLinearMap.comp (N t).toSubmodule.subtype, fun k ↦
      LinearMap.ext fun x ↦ (q₀ t).isIntertwining _ _ k x.val⟩
  have hsurj (t : Ray) : Function.Surjective (q₁ t) := by
    intro y
    obtain ⟨x, rfl⟩ := hq t y
    exact ⟨⟨(F t).symm x, Submodule.mem_top⟩, by
      change Representations.linearMap (q t) (F t ((F t).symm x)) = _
      rw [LinearEquiv.apply_symm_apply]⟩
  have hocc (t : Ray) : Occurs δ (κ t) :=
    (compactType_occurs_iff_point_occurs ε hε μ (J t).coaction).mp (hμ t)
  have hLie (t : Ray) (X : g) (x : S₀.V) :
      q₀ t (α t X x) = (J t).action X (q₀ t x) := by
    change Representations.linearMap (q t) (F t ((F t).symm ((S t).action X (F t x)))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact (Representations.morphism_intertwines (q t)).1 X (F t x)
  have hEnv (t : Ray) (D : UniversalEnvelopingAlgebra ℂ g) (x : S₀.V) :
      q₀ t (ρ t D x) = lift ℂ (J t).action D (q₀ t x) :=
    intertwines_enveloping_lift (α t) (J t).action (q₀ t).toLinearMap (hLie t) D x
  have hμeq := compactType_isotypic_eq_point_isotypic ε hε μ S₀.coaction
  have hτeq := compactType_isotypic_eq_point_isotypic ε hε τ S₀.coaction
  have hp (t : Ray) (x : isotypic δ kV) (hx : x ≠ 0) :
      0 < ((H t).toForm (q₁ t ⟨x, Submodule.mem_top⟩) (q₁ t ⟨x, Submodule.mem_top⟩)).re :=
    hpos t ⟨x.val, hμeq.symm ▸ x.property⟩ (fun h ↦
      hx (Subtype.ext (congrArg (fun y : μ.isotypic S₀.coaction ↦ y.val) h)))
  have hKL (t : Ray) (X : g₀) (x y : (J t).V) :
      (H t).toForm ((J t).action ((1 : ℂ) ⊗ₜ[ℝ] X) x) y +
        (H t).toForm x ((J t).action ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0 := by
    rw [(H t).lieInvariant, hconj, map_neg, neg_add_cancel]
  have hd' (t : Ray) : FiniteDimensional ℂ (isotypic θ (κ t)) ∧
      Module.finrank ℂ (isotypic θ (κ t)) = d := by
    rw [← compactType_isotypic_eq_point_isotypic ε hε τ (J t).coaction]
    exact hd t
  obtain ⟨⟨a, ha⟩, b, hb⟩ := algebraic_compact_deformation_witnesses_of_constant_dimension
    kV δ θ hm H₀ hs₀ hp₀ hk₀ bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ S₀.action.toLinearMap Δ hρ
    (p ε P.adjoint) κ (fun t ↦ (J t).action) (fun t ↦ isSimpleModule_of_irreducible_pair _ ε hε (hJ t))
    (fun t k X x ↦ (J t).atPoint_action (ε k).ofConv X x)
    N q₁ hsurj hocc (fun _ _ ↦ Submodule.mem_top) (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun t D x ↦ hEnv t D x.val) (fun t ↦ (H t).toForm) (fun t ↦ (H t).hermitian)
    (fun t ↦ (hH t).1) (fun t k x y ↦ by
      change (H t).toForm (atPoint (ε k).ofConv (J t).coaction x)
        (atPoint (ε k).ofConv (J t).coaction y) = (H t).toForm x y
      simpa only [hreal] using (H t).compactInvariant (ε k) x y)
    (fun t ↦ sesquilinear_envelopingAdjoint_of_real_invariance (J t).action (J t).action
      (H t).toForm (hKL t))
    hp Y ⟨u.val, hμeq ▸ u.property⟩ ⟨v.val, hτeq ▸ v.property⟩ hSym hne d hd'
  let a' := q₀ z a
  have ha' : a' ∈ isotypic δ (κ z) :=
    intertwiner_mem_isotypic δ (q₀ z) a.property
  exact ⟨⟨a', (compactType_isotypic_eq_point_isotypic ε hε μ (J z).coaction).symm ▸ ha'⟩,
    ⟨b.val, (compactType_isotypic_eq_point_isotypic ε hε τ (J z).coaction).symm ▸ b.property⟩,
    ha, hb⟩

end ClassicalFPP.SectionThree
