import ClassicalFPP.SectionFourContentStagesRadicalSplit
import ClassicalFPP.SectionFourRationalSumDeterminant
import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The actual compact normalization determinant for nested content parabolics. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "R" => (N).relative
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "B₂" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (F ∘ c)
local notation "φ" => contentCompactComplexStagesRestriction n c (F ∘ c) (fun i j hij ↦ congrArg F hij)
local notation "E" => contentStagesRadicalSplit n μ hμ hc F hmono hodd hs
local notation "d₂" => corestrictRationalComodule (φ).toCoalgHom (Q₂).radicalCoaction

private theorem split_inl_ambient :
    (Q₁).u.incl.toLinearMap.comp ((E).toLinearMap.comp (LinearMap.inl ℂ (Q₂).u (R).radical.V)) =
      (Q₂).u.incl.toLinearMap := by
  apply LinearMap.ext
  intro u
  change (E (u, 0) : g) = (u : g)
  rw [contentStagesRadicalSplit_apply, map_zero, ZeroMemClass.coe_zero, add_zero]

private theorem split_inr_ambient :
    (Q₁).u.incl.toLinearMap.comp ((E).toLinearMap.comp (LinearMap.inr ℂ (Q₂).u (R).radical.V)) =
      (Q₂).l.incl.toLinearMap.comp (R).radicalEmbedding := by
  apply LinearMap.ext
  intro v
  change (E (0, v) : g) = ((R).radicalEmbedding v : g)
  rw [contentStagesRadicalSplit_apply, ZeroMemClass.coe_zero, zero_add]

/-- The outer nilradical inclusion intertwines the actual finer compact
actions after the genuine compact stages restriction. -/
theorem contentStagesRadicalSplit_inl_rational :
    (((E).toLinearMap.comp (LinearMap.inl ℂ (Q₂).u (R).radical.V)).rTensor B).comp (d₂).coact =
      (Q₁).radicalCoaction.coact.comp ((E).toLinearMap.comp (LinearMap.inl ℂ (Q₂).u (R).radical.V)) := by
  let f := (E).toLinearMap.comp (LinearMap.inl ℂ (Q₂).u (R).radical.V)
  apply colinear_of_algebraicPoints (compactLeviComplexAlgebraicPointsSeparate n c)
  intro p u
  apply Subtype.val_injective
  have hf := atPoint_natural p (Q₁).u.incl.toLinearMap (Q₁).radical_adjoint (f u)
  have ho := atPoint_natural (p.comp (φ).toAlgHom) (Q₂).u.incl.toLinearMap (Q₂).radical_adjoint u
  have hfu (v : (Q₂).u) : (f v : g) = (v : g) :=
    LinearMap.congr_fun (split_inl_ambient n μ hμ hc F hmono hodd hs) v
  have hp : (p.comp (φ).toAlgHom).comp (Q₂).restriction.toAlgHom =
      p.comp (Q₁).restriction.toAlgHom := by
    ext z
    exact congrArg p (DFunLike.congr_fun (N).compact_eq z)
  calc
    (atPoint p (Q₁).radicalCoaction (f u) : g) =
        atPoint p (Q₁).ambientPair.adjoint (f u : g) := hf.symm
    _ = atPoint (p.comp (Q₁).restriction.toAlgHom) (originalSymplecticCartanPair n).adjoint (u : g) := by
      rw [hfu, (Q₁).ambient_point_restriction]
    _ = atPoint (p.comp (φ).toAlgHom) (Q₂).ambientPair.adjoint (u : g) := by
      rw [(Q₂).ambient_point_restriction, hp]
    _ = (atPoint (p.comp (φ).toAlgHom) (Q₂).radicalCoaction u : g) := ho
    _ = (f (atPoint p (d₂) u) : g) := by
      rw [hfu, pairCoordinate_corestrict_atPoint]

/-- The relative nilradical inclusion intertwines its actual rational
adjoint action with the original fine compact action. -/
theorem contentStagesRadicalSplit_inr_rational :
    (((E).toLinearMap.comp (LinearMap.inr ℂ (Q₂).u (R).radical.V)).rTensor B).comp (R).radical.coact =
      (Q₁).radicalCoaction.coact.comp ((E).toLinearMap.comp (LinearMap.inr ℂ (Q₂).u (R).radical.V)) := by
  let f := (E).toLinearMap.comp (LinearMap.inr ℂ (Q₂).u (R).radical.V)
  apply coact_inclusion (R).radical.coact (Q₁).radicalCoaction.coact
    (Q₁).ambientPair.adjoint.coact f (Q₁).u.incl.toLinearMap Subtype.val_injective ?_ (Q₁).radical_adjoint
  change ((((Q₁).u.incl.toLinearMap.comp f).rTensor B).comp (R).radical.coact) =
    (Q₁).ambientPair.adjoint.coact.comp ((Q₁).u.incl.toLinearMap.comp f)
  have he := split_inr_ambient n μ hμ hc F hmono hodd hs
  change (Q₁).u.incl.toLinearMap.comp f = (Q₂).l.incl.toLinearMap.comp (R).radicalEmbedding at he
  rw [he]
  letI := (R).radical.coaction
  letI := (R).ambientPair.adjoint
  letI := (Q₁).ambientPair.adjoint
  let i : TauCeti.Comodule.Hom ℂ B (R).radical.V (Q₂).l :=
    ⟨(R).radicalEmbedding, (R).radical_adjoint⟩
  let j : TauCeti.Comodule.Hom ℂ B (Q₂).l g :=
    ⟨(Q₂).l.incl.toLinearMap,
      contentStagesAmbient_adjoint n c (F ∘ c) (fun i j hij ↦ congrArg F hij)⟩
  exact (j.comp i).map_coact

/-- The determinant normalization of the fine nilradical is the product
of the restricted outer determinant and the actual relative determinant. -/
theorem contentStages_determinant_coefficient :
    (Q₁).determinantCharacter =
      (φ) (Q₂).determinantCharacter * ((R).determinant.value : B) := by
  letI := (R).radical_finite
  have hd := rational_sum_determinant_coefficient (d₂) (R).radical.coaction (Q₁).radicalCoaction
    (E) (contentStagesRadicalSplit_inl_rational n μ hμ hc F hmono hodd hs)
    (contentStagesRadicalSplit_inr_rational n μ hμ hc F hmono hodd hs)
    (compactLeviComplexAlgebraicPointsSeparate n c)
  have ho : (letI := d₂; (coefficientMatrix (C := B) (Module.finBasis ℂ (Q₂).u)).det) =
      (φ) (Q₂).determinantCharacter := by
    apply compactLeviComplexAlgebraicPointsSeparate n c
    intro p
    have he : atPoint p (d₂) = atPoint (p.comp (φ).toAlgHom) (Q₂).radicalCoaction :=
      LinearMap.ext fun u ↦ pairCoordinate_corestrict_atPoint (φ) (Q₂).radicalCoaction p u
    rw [← det_atPoint p (d₂), he, det_atPoint (p.comp (φ).toAlgHom) (Q₂).radicalCoaction]
    rfl
  change (Q₁).determinantCharacter = _ at hd
  rw [ho] at hd
  rw [RelativeNormalizedInductionData.determinant, pairDeterminantCharacter_one_value]
  exact hd

end ClassicalFPP.SectionFour
