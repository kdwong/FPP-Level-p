import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveQuaternionicProposition52
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.CompactRealPoints
import ClassicalFPP.RationalKillingFixed
import ClassicalFPP.RationalCompactGKModule

/-! Application of the algebraic deformation theorem to the selected family. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryStandardModule

local notation "Ray" => Set.Ici (0 : ℝ)
private abbrev v₀ : Ray := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩
private abbrev v₁ : Ray := ⟨1, show (0 : ℝ) ≤ 1 from zero_le_one⟩
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r

private local instance deformationDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

/-- The given equivalence intertwines the two compact coactions. -/
def preservesCompactCoaction {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing l] [LieAlgebra ℂ l] {Q : GKCoordinates B l} [Q.Presentation]
    (U V : Representations.{0} Q) (e : U.V ≃ₗ[ℂ] V.V) : Prop :=
  e.toLinearMap.rTensor B ∘ₗ U.coact = V.coact ∘ₗ e.toLinearMap

section DeformationData

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀]
  (P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)) [P.Presentation]
  {K : Type} [Group K] (κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
  (S : ℝ → Representations.{0} P) (δ τ : CompactType A₀)
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "ρ₀" => (pointRepresentation (S 0).coaction).comp κ
local notation "lowestRep" => (pointRepresentation δ.action).comp κ
local notation "ν" => (pointRepresentation τ.action).comp κ
local notation "α₀" => (pointRepresentation P.adjoint).comp κ

/-- Actual objects satisfying the hypotheses of the algebraic deformation
theorem. In particular, `dimension_constant` concerns the entire selected
detecting isotypic space. The quotient maps come from stable submodules of
the original standard module. -/
structure SelectedCompactFamily : Type 1 where
  action : Ray → g →ₗ⁅ℂ⁆ Module.End ℂ (S 0).V
  transport : ∀ t : Ray, (S 0).V ≃ₗ[ℂ] (S t.val).V
  transport_compact : ∀ t : Ray, preservesCompactCoaction (S 0) (S t.val) (transport t)
  transport_action : ∀ (t : Ray) X u, transport t (action t X u) =
    (S t.val).action X (transport t u)
  affine : ∀ (t : Ray) X u,
    action t X u = action v₀ X u + (t.val : ℂ) • (action v₁ X u - action v₀ X u)
  source_semisimple : IsSemisimpleRepresentation ρ₀
  lowest_irreducible : IsIrreducible lowestRep
  detecting_irreducible : IsIrreducible ν
  detecting_finite : FiniteDimensional ℂ (Representation.IntertwiningMap ν ρ₀)
  lowest_multiplicity : Module.finrank ℂ (Representation.IntertwiningMap lowestRep ρ₀) = 1
  reference : (S 0).V →ₗ⋆[ℂ] (S 0).V →ₗ[ℂ] ℂ
  reference_symmetric : reference.IsSymm
  reference_positive : ∀ u, u ≠ 0 → 0 < (reference u u).re
  reference_invariant : ∀ k u w, reference (ρ₀ k u) (ρ₀ k w) = reference u w
  direction_symmetric : ∀ (Y : g₀) u w,
    reference (action v₁ ((1 : ℂ) ⊗ₜ[ℝ] Y) u - action v₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) u) w =
      reference u (action v₁ ((1 : ℂ) ⊗ₜ[ℝ] Y) w - action v₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) w)
  lowest_form : (Fin δ.dim → ℂ) →ₗ⋆[ℂ] (Fin δ.dim → ℂ) →ₗ[ℂ] ℂ
  lowest_form_symmetric : lowest_form.IsSymm
  lowest_form_positive : ∀ u, u ≠ 0 → 0 < (lowest_form u u).re
  lowest_form_invariant : ∀ k u w, lowest_form (lowestRep k u) (lowestRep k w) = lowest_form u w
  detecting_form : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ
  detecting_form_symmetric : detecting_form.IsSymm
  detecting_form_positive : ∀ u, u ≠ 0 → 0 < (detecting_form u u).re
  detecting_form_invariant : ∀ k u w, detecting_form (ν k u) (ν k w) = detecting_form u w
  selected : Ray → Representations.{0} P
  selected_irreducible : ∀ t : Ray, (selected t).IsIrreducible
  selected_admissible : ∀ t : Ray, HasFiniteMultiplicities (selected t).coaction
  selected_subquotient : ∀ t : Ray, Representations.IsSubquotient (selected t) (S t.val)
  selected_lowest : ∀ t : Ray, δ.Occurs (selected t).coaction
  selected_unique : ∀ (t : Ray) (Y : Representations.{0} P),
    Y.IsIrreducible → Representations.IsSubquotient Y (S t.val) →
      δ.Occurs Y.coaction → Nonempty (selected t ≅ Y)
  selected_semisimple : ∀ t : Ray,
    IsSemisimpleRepresentation ((pointRepresentation (selected t).coaction).comp κ)
  selected_simple : ∀ t : Ray, IsSimpleModule
    (jointActionAlgebra ((pointRepresentation (selected t).coaction).comp κ) (selected t).action)
    (selected t).V
  selected_covariance : ∀ (t : Ray) k X u,
    ((pointRepresentation (selected t).coaction).comp κ) k ((selected t).action X u) =
      (selected t).action (α₀ k X) (((pointRepresentation (selected t).coaction).comp κ) k u)
  domain : Ray → Subrepresentation ρ₀
  quotient : ∀ t : Ray, (domain t).toRepresentation.IntertwiningMap
    ((pointRepresentation (selected t).coaction).comp κ)
  quotient_surjective : ∀ t : Ray, Function.Surjective (quotient t)
  lowest_occurs : ∀ t : Ray, Occurs lowestRep ((pointRepresentation (selected t).coaction).comp κ)
  domain_contains_lowest : ∀ (t : Ray) (u : isotypic lowestRep ρ₀), u.val ∈ (domain t).toSubmodule
  domain_stable : ∀ (t : Ray) B u, u ∈ (domain t).toSubmodule →
    lift ℂ (action t) B u ∈ (domain t).toSubmodule
  quotient_action : ∀ (t : Ray) B (u : (domain t).toSubmodule),
    quotient t ⟨lift ℂ (action t) B u, domain_stable t B u u.property⟩ =
      lift ℂ (selected t).action B (quotient t u)
  form : ∀ t : Ray, (selected t).V →ₗ⋆[ℂ] (selected t).V →ₗ[ℂ] ℂ
  form_symmetric : ∀ t : Ray, (form t).IsSymm
  form_separating : ∀ t : Ray, (form t).SeparatingLeft
  form_invariant : ∀ (t : Ray) k u w,
    form t (((pointRepresentation (selected t).coaction).comp κ) k u)
      (((pointRepresentation (selected t).coaction).comp κ) k w) = form t u w
  form_adjoint : ∀ (t : Ray) B u w, form t (lift ℂ (selected t).action B u) w =
    form t u (lift ℂ (selected t).action (complexEnvelopingAdjoint g₀ B) w)
  normalized_lowest : ∀ (t : Ray) (u w : isotypic lowestRep ρ₀),
    form t (quotient t ⟨u, domain_contains_lowest t u⟩)
      (quotient t ⟨w, domain_contains_lowest t w⟩) = reference u w
  dimension : ℕ
  dimension_constant : ∀ t : Ray,
    FiniteDimensional ℂ (isotypic ν ((pointRepresentation (selected t).coaction).comp κ)) ∧
      Module.finrank ℂ (isotypic ν ((pointRepresentation (selected t).coaction).comp κ)) = dimension
  real_direction : g₀
  lowest_vector : isotypic lowestRep ρ₀
  detecting_vector : isotypic ν ρ₀
  detects : reference detecting_vector
    (action v₁ ((1 : ℂ) ⊗ₜ[ℝ] real_direction) lowest_vector -
      action v₀ ((1 : ℂ) ⊗ₜ[ℝ] real_direction) lowest_vector) ≠ 0

/-- The two signs at the origin follow from the constant-dimension theorem
of Section 3 for the actual selected quotients. -/
theorem quaternionicSelectedDeformation_signs
    (W : SelectedCompactFamily P κ S δ τ) :
    ((∃ u : isotypic ((pointRepresentation δ.action).comp κ)
         ((pointRepresentation (S 0).coaction).comp κ),
       0 < (W.form v₀
         (W.quotient v₀ ⟨u, W.domain_contains_lowest v₀ u⟩)
         (W.quotient v₀ ⟨u, W.domain_contains_lowest v₀ u⟩)).re) ∧
     (∃ w : isotypic ((pointRepresentation τ.action).comp κ)
         ((pointRepresentation (W.selected v₀).coaction).comp κ),
       (W.form v₀ w w).re < 0)) := by
  classical
  let ρ := (pointRepresentation
    (S 0).coaction).comp κ
  let α := (pointRepresentation
    P.adjoint).comp κ
  let selectedRep t := (pointRepresentation (W.selected t).coaction).comp κ
  letI := W.detecting_finite
  letI := W.source_semisimple
  letI := W.lowest_irreducible
  letI := W.detecting_irreducible
  letI : ∀ t : Ray, IsSemisimpleRepresentation (selectedRep t) := W.selected_semisimple
  let Δ := (W.action v₁).toLinearMap - (W.action v₀).toLinearMap
  have hAffine t X : lift ℂ (W.action t) (UniversalEnvelopingAlgebra.ι ℂ X) =
      (W.action v₀).toLinearMap X + (t.val : ℂ) • Δ X := by
    rw [lift_ι_apply]
    exact LinearMap.ext (W.affine t X)
  have hpositive t (u : isotypic lowestRep ρ) (hu : u ≠ 0) :
      0 < (W.form t (W.quotient t ⟨u, W.domain_contains_lowest t u⟩)
        (W.quotient t ⟨u, W.domain_contains_lowest t u⟩)).re := by
    rw [W.normalized_lowest]
    exact W.reference_positive u (fun hz ↦ hu (Subtype.ext hz))
  exact SectionThree.algebraic_compact_deformation_witnesses_of_constant_dimension
    ρ lowestRep ν W.lowest_multiplicity W.reference W.reference_symmetric
    W.reference_positive W.reference_invariant
    W.lowest_form W.lowest_form_symmetric W.lowest_form_positive W.lowest_form_invariant
    W.detecting_form W.detecting_form_symmetric W.detecting_form_positive W.detecting_form_invariant
    (fun t ↦ lift ℂ (W.action t)) (W.action v₀).toLinearMap Δ hAffine α selectedRep
    (fun t ↦ (W.selected t).action) W.selected_simple W.selected_covariance
    W.domain W.quotient W.quotient_surjective W.lowest_occurs
    W.domain_contains_lowest W.domain_stable W.quotient_action
    W.form W.form_symmetric W.form_separating W.form_invariant W.form_adjoint hpositive
    W.real_direction W.lowest_vector W.detecting_vector
    (W.direction_symmetric W.real_direction) W.detects W.dimension W.dimension_constant

end DeformationData

/-- Specialization to the two compact groups of real points. -/
abbrev QuaternionicSelectedFamily (s m : ℕ)
    (S : ℝ → Representations.{0} (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates)
    (δ τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) :=
  SelectedCompactFamily (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates
    (productPointHom R[s + m] R[s]
      (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])) S δ τ

/-- The selected deformation together with uniqueness of the constituent
carrying the specified lowest type in every ordering of the inducing
parameters. -/
structure QuaternionicSelectedDeformation (s m : ℕ) (lam : Weight s)
    (F : QuaternionicDeformationParameters s m lam)
    (δ τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    extends SelectedCompactFamily (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates
      (productPointHom R[s + m] R[s]
        (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s]))
      (fun v ↦ quaternionicResidualOrdinaryStandardModule s m lam (F.exponentsAt v)) δ τ where
  selected_unique_chamber : ∀ (t : Ray) (a : QuaternionicOrdinaryChamber s)
      (Y : Representations.{0} (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates),
    Y.IsIrreducible →
    Representations.IsSubquotient Y (quaternionicChamberStandardModule s m lam (F.exponentsAt t.val) a) →
    δ.Occurs Y.coaction → Nonempty (selected t ≅ Y)

end ClassicalFPP.SectionFive
