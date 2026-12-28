import ClassicalFPP.NestedParabolicDeterminants
import ClassicalFPP.ParabolicCoinvariantAdjunction

noncomputable section

set_option quotPrecheck false

open ClassicalFPP.ProperThetaStableParabolic
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative
local notation "φ" => (R).compact.coordinate
local notation "i" => LieSubalgebra.inclusion N.parabolic_le
local notation "s" => LieSubalgebra.inclusion Q₂.levi_le_parabolic
local notation "p" => Q₂.projection

/-- The outer parabolic with the fine compact group. -/
abbrev fineOuterParabolicPair : GKCoordinates B₁ Q₂.q := coordinateRestrictedPair Q₂.parabolicPair φ

/-- The compact restriction from the outer to the fine compact group
on the outer parabolic. -/
abbrev fineOuterParabolicCompactRestriction :
    GKCoordinates.CompactRestriction Q₂.parabolicPair N.fineOuterParabolicPair :=
  coordinatePairRestriction Q₂.parabolicPair φ

local notation "F" => N.fineOuterParabolicPair

private theorem outerTangent_eq_fine (D : AlgebraicGroupLieAlgebra ℂ B₁) :
    Q₂.ambientPair.inclusion (coordinateTangentMap φ D) = Q₁.ambientPair.inclusion D := by
  rw [Q₂.compactPairRestriction.inclusion_eq, Q₁.compactPairRestriction.inclusion_eq,
    LieHom.comp_apply, LieHom.comp_apply]
  apply congrArg P.pairCoordinates.inclusion
  apply tangentFunctional_injective
  rw [← Q₂.compactPairRestriction.tangent_eq, ← Q₁.compactPairRestriction.tangent_eq,
    coordinateTangentMap_functional]
  exact LinearMap.ext fun z ↦
    congrArg (tangentFunctional B₁ D) (DFunLike.congr_fun N.compact_eq z)

/-- The restriction of the outer ambient compact group to the fine one
acts through the original fine ambient pair. -/
def fineAmbientCompactRestriction : GKCoordinates.CompactRestriction Q₂.ambientPair Q₁.ambientPair where
  coordinate := φ
  tangent := coordinateTangentMap φ
  inclusion_eq := LieHom.ext fun D ↦ (N.outerTangent_eq_fine D).symm
  tangent_eq D := (coordinateTangentMap_functional φ D).symm
  adjoint_eq := by
    have hc : Q₁.compactPairRestriction.coordinate.toCoalgHom.toLinearMap =
        (φ).toCoalgHom.toLinearMap.comp Q₂.compactPairRestriction.coordinate.toCoalgHom.toLinearMap :=
      LinearMap.ext fun z ↦ (DFunLike.congr_fun N.compact_eq z).symm
    rw [Q₁.compactPairRestriction.adjoint_eq, Q₂.compactPairRestriction.adjoint_eq,
      ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hc]

theorem fineOuterParabolic_inclusion : Q₂.q.incl.comp (F).inclusion = Q₁.ambientPair.inclusion := by
  apply LieHom.ext
  intro D
  exact (DFunLike.congr_fun Q₂.parabolic_inclusion (coordinateTangentMap φ D)).trans (N.outerTangent_eq_fine D)

theorem fineOuterParabolic_adjoint :
    Q₂.q.incl.toLinearMap.rTensor B₁ ∘ₗ (F).adjoint.coact =
      Q₁.ambientPair.adjoint.coact ∘ₗ Q₂.q.incl.toLinearMap := by
  letI := Q₂.parabolicPair.adjoint
  letI := Q₂.ambientPair.adjoint
  let f : Hom ℂ B₂ Q₂.q 𝔤 := ⟨Q₂.q.incl.toLinearMap, Q₂.parabolic_adjoint⟩
  let _ := corestrictRationalComodule (φ).toCoalgHom Q₂.parabolicPair.adjoint
  let _ := corestrictRationalComodule (φ).toCoalgHom Q₂.ambientPair.adjoint
  have hf := (corestrictHom (φ).toCoalgHom f).map_coact
  change _ = ((corestrictRationalComodule (φ).toCoalgHom Q₂.ambientPair.adjoint).coact).comp
    Q₂.q.incl.toLinearMap at hf
  have hδ : (corestrictRationalComodule (φ).toCoalgHom Q₂.ambientPair.adjoint).coact =
      Q₁.ambientPair.adjoint.coact := N.fineAmbientCompactRestriction.adjoint_eq.symm
  rw [hδ] at hf
  exact hf

theorem fineParabolic_inclusion : (i).comp Q₁.parabolicPair.inclusion = (F).inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  exact (DFunLike.congr_fun Q₁.parabolic_inclusion D).trans
    (DFunLike.congr_fun N.fineOuterParabolic_inclusion D).symm

theorem fineParabolic_adjoint :
    (i).toLinearMap.rTensor B₁ ∘ₗ Q₁.parabolicPair.adjoint.coact = (F).adjoint.coact ∘ₗ (i).toLinearMap :=
  coact_inclusion _ _ Q₁.ambientPair.adjoint.coact (i).toLinearMap
    Q₂.q.incl.toLinearMap Subtype.val_injective Q₁.parabolic_adjoint N.fineOuterParabolic_adjoint

theorem outerSection_inclusion : (s).comp (R).ambientPair.inclusion = (F).inclusion := by
  apply LieHom.ext
  intro D
  have ht : (R).compact.tangent D = coordinateTangentMap φ D := by
    apply tangentFunctional_injective
    exact ((R).compact.tangent_eq D).symm.trans (coordinateTangentMap_functional φ D).symm
  change s ((R).ambientPair.inclusion D) = Q₂.parabolicPair.inclusion (coordinateTangentMap φ D)
  rw [(R).compact.inclusion_eq, LieHom.comp_apply, ht]
  exact DFunLike.congr_fun Q₂.parabolicLevi_inclusion _

theorem outerSection_adjoint :
    (s).toLinearMap.rTensor B₁ ∘ₗ (R).ambientPair.adjoint.coact = (F).adjoint.coact ∘ₗ (s).toLinearMap := by
  letI := Q₂.leviPair.adjoint
  letI := Q₂.parabolicPair.adjoint
  let j : Hom ℂ B₂ Q₂.l Q₂.q := ⟨(s).toLinearMap, Q₂.parabolicLevi_adjoint⟩
  have hδ : (R).ambientPair.adjoint.coact =
      (corestrictRationalComodule (φ).toCoalgHom Q₂.leviPair.adjoint).coact := (R).compact.adjoint_eq
  let _ := corestrictRationalComodule (φ).toCoalgHom Q₂.parabolicPair.adjoint
  let _ := corestrictRationalComodule (φ).toCoalgHom Q₂.leviPair.adjoint
  rw [hδ]
  exact (corestrictHom (φ).toCoalgHom j).map_coact

theorem outerProjection_inclusion : (p).comp (F).inclusion = (R).ambientPair.inclusion := by
  apply LieHom.ext
  intro D
  rw [← N.outerSection_inclusion, LieHom.comp_apply, LieHom.comp_apply, Q₂.projection_levis]

theorem outerProjection_adjoint :
    (p).toLinearMap.rTensor B₁ ∘ₗ (F).adjoint.coact = (R).ambientPair.adjoint.coact ∘ₗ (p).toLinearMap := by
  letI := Q₂.leviPair.adjoint
  letI := Q₂.parabolicPair.adjoint
  let j : Hom ℂ B₂ Q₂.q Q₂.l := ⟨(p).toLinearMap, Q₂.projection_rational⟩
  have hδ : (R).ambientPair.adjoint.coact =
      (corestrictRationalComodule (φ).toCoalgHom Q₂.leviPair.adjoint).coact := (R).compact.adjoint_eq
  let _ := corestrictRationalComodule (φ).toCoalgHom Q₂.parabolicPair.adjoint
  let _ := corestrictRationalComodule (φ).toCoalgHom Q₂.leviPair.adjoint
  rw [hδ]
  exact (corestrictHom (φ).toCoalgHom j).map_coact

/-- The relative parabolic includes in the fine parabolic along the
section of the outer Levi projection. -/
def relativeParabolicSection : (R).parabolic →ₗ⁅ℂ⁆ Q₁.q where
  toFun x := ⟨(x.val : 𝔤),
    (congrArg (fun S : LieSubalgebra ℂ Q₂.l ↦ (x : Q₂.l) ∈ S) N.parabolic_eq).mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem relativeParabolicSection_inclusion :
    N.relativeParabolicSection.comp (R).parabolicPair.inclusion = Q₁.parabolicPair.inclusion := by
  apply LieHom.ext
  intro D
  apply LieSubalgebra.inclusion_injective N.parabolic_le
  exact ((congrArg (s) (DFunLike.congr_fun (R).parabolic_inclusion D)).trans
    (DFunLike.congr_fun N.outerSection_inclusion D)).trans
      (DFunLike.congr_fun N.fineParabolic_inclusion D).symm

theorem relativeParabolicSection_adjoint :
    N.relativeParabolicSection.toLinearMap.rTensor B₁ ∘ₗ (R).parabolicPair.adjoint.coact =
      Q₁.parabolicPair.adjoint.coact ∘ₗ N.relativeParabolicSection.toLinearMap := by
  refine coact_inclusion _ _ (F).adjoint.coact N.relativeParabolicSection.toLinearMap (i).toLinearMap
    (LieSubalgebra.inclusion_injective N.parabolic_le) ?_ N.fineParabolic_adjoint
  change (((s).toLinearMap.comp (R).parabolic.incl.toLinearMap).rTensor B₁).comp (R).parabolicPair.adjoint.coact =
    (F).adjoint.coact.comp ((s).toLinearMap.comp (R).parabolic.incl.toLinearMap)
  rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, (R).parabolic_adjoint,
    ← LinearMap.comp_assoc, N.outerSection_adjoint, LinearMap.comp_assoc]

variable (hu : Q₂.u ≤ Q₁.u)

/-- The outer projection maps the fine parabolic onto the relative
parabolic and its kernel is the outer radical. -/
def fineParabolicProjection (hu : Q₂.u ≤ Q₁.u) : Q₁.q →ₗ⁅ℂ⁆ (R).parabolic where
  toFun x := ⟨p (i x), by
    rw [N.parabolic_eq]
    have h : p (i x - s (p (i x))) = 0 := by rw [map_sub, Q₂.projection_levis, sub_self]
    have h' : (x : 𝔤) - (p (i x) : 𝔤) ∈ Q₁.u := hu ((Q₂.projection_kernel _).mp h)
    change (p (i x) : 𝔤) ∈ Q₁.q
    rw [show (p (i x) : 𝔤) = (x : 𝔤) - ((x : 𝔤) - (p (i x) : 𝔤)) by abel]
    exact Q₁.q.sub_mem x.property (Q₁.radical_le_parabolic h')⟩
  map_add' x y := Subtype.ext (map_add ((p).comp (i)) x y)
  map_smul' a x := Subtype.ext (map_smul ((p).comp (i)) a x)
  map_lie' := by
    intro x y
    exact Subtype.ext (((p).comp (i)).map_lie x y)

theorem fineProjection_section (x : (R).parabolic) :
    N.fineParabolicProjection hu (N.relativeParabolicSection x) = x :=
  Subtype.ext (Q₂.projection_levis x.val)

theorem fineProjection_kernel_lift (x : Q₂.q) (hx : p x = 0) :
    ∃ y : Q₁.q, N.fineParabolicProjection hu y = 0 ∧ i y = x := by
  let y : Q₁.q := ⟨(x : 𝔤), Q₁.radical_le_parabolic (hu ((Q₂.projection_kernel x).mp hx))⟩
  exact ⟨y, Subtype.ext hx, Subtype.ext rfl⟩

theorem fineProjection_inclusion :
    (N.fineParabolicProjection hu).comp Q₁.parabolicPair.inclusion = (R).parabolicPair.inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  exact ((congrArg (p) (DFunLike.congr_fun N.fineParabolic_inclusion D)).trans
    (DFunLike.congr_fun N.outerProjection_inclusion D)).trans
    (DFunLike.congr_fun (R).parabolic_inclusion D).symm

theorem fineProjection_adjoint (hp : AlgebraicPointsSeparate B₁) :
    (N.fineParabolicProjection hu).toLinearMap.rTensor B₁ ∘ₗ Q₁.parabolicPair.adjoint.coact =
      (R).parabolicPair.adjoint.coact ∘ₗ (N.fineParabolicProjection hu).toLinearMap := by
  apply colinear_of_algebraicPoints hp
  intro a x
  apply Subtype.ext
  exact (congrArg Q₂.projection (atPoint_natural a (i).toLinearMap
    N.fineParabolic_adjoint x).symm).trans
    ((atPoint_natural a (p).toLinearMap N.outerProjection_adjoint (i x)).symm.trans
      (atPoint_natural a (R).parabolic.incl.toLinearMap (R).parabolic_adjoint
        (N.fineParabolicProjection hu x)))

theorem projection_fineProjection (x : Q₁.q) :
    (R).projection (N.fineParabolicProjection hu x) = Q₁.projection x := by
  let z := N.relativeParabolicSection (N.fineParabolicProjection hu x)
  have h₀ : p (i (x - z)) = 0 := by
    rw [map_sub, map_sub]
    change p (i x) - p (s (p (i x))) = 0
    rw [Q₂.projection_levis, sub_self]
  have h₁ : Q₁.projection (x - z) = 0 :=
    (Q₁.projection_kernel _).mpr (hu ((Q₂.projection_kernel _).mp h₀))
  have h₂ : Q₁.projection x = Q₁.projection z := by
    rw [map_sub, sub_eq_zero] at h₁
    exact h₁
  exact (N.projection_eq (N.fineParabolicProjection hu x)).trans h₂.symm

set_option maxHeartbeats 520000 in
/-- The infinitesimal determinant of the fine radical, on the full
fine parabolic, is the sum of the two successive normalization traces. -/
theorem determinantTrace_fineParabolic
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (x : Q₁.q) :
    Q₁.determinantTrace (Q₁.projection x) =
      Q₂.determinantTrace (p (i x)) + (R).determinant.differential (N.fineParabolicProjection hu x) := by
  letI := (R).radical_finite
  let E := N.radicalSum hu hsum
  let c := LieSubalgebra.inclusion Q₁.radical_le_parabolic
  let a₁ := Q₁.radicalAction x
  let a₂ := Q₂.radicalAction (i x)
  let ar := (R).radical.action (N.fineParabolicProjection hu x)
  have h₂ (v : Q₂.u) : a₁ (E (v, 0)) = E (a₂ v, 0) := by
    apply Subtype.ext
    change (a₁ (E (v, 0)) : 𝔤) = (E (a₂ v, 0) : 𝔤)
    dsimp only [a₁, E]
    rw [Q₁.radical_lie, N.radicalSum_apply, N.radicalSum_apply, map_zero, add_zero, add_zero]
    exact (Q₂.radical_lie (i x) v).symm
  have hpr (v : (R).radical.V) : p (i (c (E (0, v)))) = (R).radicalEmbedding v := by
    have hv : i (c (E (0, v))) = s ((R).radicalEmbedding v) := Subtype.ext (by
      change (E (0, v) : 𝔤) = ((R).radicalEmbedding v : 𝔤)
      rw [N.radicalSum_apply, ZeroMemClass.coe_zero, zero_add]
      rfl)
    rw [hv, Q₂.projection_levis]
  have hproj (v : (R).radical.V) : p (i (c (a₁ (E (0, v))))) = (R).radicalEmbedding (ar v) := by
    have hv : c (a₁ (E (0, v))) = ⁅x, c (E (0, v))⁆ := Subtype.ext (Q₁.radical_lie x _)
    rw [hv, LieHom.map_lie, LieHom.map_lie, hpr]
    exact ((R).radical_action (N.fineParabolicProjection hu x) v).symm
  have hr (v : (R).radical.V) : (E.symm (a₁ (E (0, v)))).2 = ar v := by
    let w := a₁ (E (0, v)) - E (0, ar v)
    have hw : p (i (c w)) = 0 := by
      dsimp only [w]
      rw [map_sub, map_sub, map_sub, hproj, hpr, sub_self]
    let u : Q₂.u := ⟨(w : 𝔤), (Q₂.projection_kernel (i (c w))).mp hw⟩
    have hu' : E (u, ar v) = a₁ (E (0, v)) := by
      apply Subtype.ext
      rw [N.radicalSum_apply]
      change (a₁ (E (0, v)) : 𝔤) - (E (0, ar v) : 𝔤) +
        ((R).radicalEmbedding (ar v) : 𝔤) = (a₁ (E (0, v)) : 𝔤)
      rw [N.radicalSum_apply, ZeroMemClass.coe_zero, zero_add]
      exact sub_add_cancel _ _
    rw [← hu', E.symm_apply_apply]
  have he := (filtered_determinant_trace E a₁ a₂ ar h₂ hr).2
  have hdet : (R).determinant.differential (N.fineParabolicProjection hu x) =
      LinearMap.trace ℂ (R).radical.V ar := by
    exact pairDeterminantCharacter_one_apply (R).radical (N.fineParabolicProjection hu x)
  exact (Q₁.trace_radicalAction_eq_trace_levi x).symm.trans
    (he.trans (congrArg₂ (· + ·) (Q₂.trace_radicalAction_eq_trace_levi (i x)) hdet.symm))

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
