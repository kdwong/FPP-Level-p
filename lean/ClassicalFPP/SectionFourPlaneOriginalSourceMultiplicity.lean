import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalSourceOccurrence
import ClassicalFPP.SectionFourPlaneSourceMultiplicity
import ClassicalFPP.SectionFourPlaneNormalizedTransition

/-! Multiplicity one of the original source compact type in the actual induced representation. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance sourceMultiplicityReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance sourceMultiplicityTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {U D : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup D] [Module ℂ D]
  (ρ : Representation ℂ O₂ D) (τ : Representation ℂ planeCompactGroup U)

theorem planeOriginalCompactEvaluation_equivariant (B : O₂)
    (f : planeOriginalCompactInducedSpace ρ) :
    planeOriginalCompactEvaluation ρ
      (planeOriginalSpecialOrthogonalInduction ρ (planeOriginalPlaneCompactInclusion B) f) =
      ρ B (planeOriginalCompactEvaluation ρ f) := by
  let c := planeOriginalCompactPlaneEquiv.symm B
  let i := Subgroup.inclusion
    (show planeOriginalCompactIntersection ≤ planeOriginalCompactSubgroup from inf_le_right)
  have he : planeOriginalCompactEquiv (planeOriginalPlaneCompactInclusion B) = i c :=
    planeOriginalCompactEquiv.apply_symm_apply (i c)
  have hf := f.val.property c 1
  change f.val.val (i c * 1) = ρ (planeOriginalCompactPlaneProjection c) (f.val.val 1) at hf
  rw [mul_one] at hf
  have hc : planeOriginalCompactPlaneProjection c = B :=
    planeOriginalCompactPlaneEquiv.apply_symm_apply B
  rw [hc] at hf
  change f.val.val (1 * planeOriginalCompactEquiv (planeOriginalPlaneCompactInclusion B)) = _
  rw [one_mul, he]
  exact hf

/-- Identity evaluation restricts an original compact intertwiner to the
actual original orthogonal-plane fibre intertwiner. -/
def planeOriginalFibreRestriction :
    (τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) →ₗ[ℂ]
      Representation.IntertwiningMap (τ.comp planeOriginalPlaneCompactInclusion) ρ where
  toFun F := ((planeOriginalCompactEvaluation ρ).comp F.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro B u
    change planeOriginalCompactEvaluation ρ (F (τ (planeOriginalPlaneCompactInclusion B) u)) = _
    rw [F.isIntertwining]
    exact planeOriginalCompactEvaluation_equivariant ρ B (F u))
  map_add' F G := by ext u; rfl
  map_smul' a F := by ext u; rfl

theorem planeOriginalFibreRestriction_injective : Function.Injective (planeOriginalFibreRestriction ρ τ) := by
  intro F G hFG
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply planeOriginalCompactEvaluation_separates ρ
  intro g
  have he := congrArg (fun H ↦ H (τ g u)) hFG
  change planeOriginalCompactEvaluation ρ (F (τ g u)) =
    planeOriginalCompactEvaluation ρ (G (τ g u)) at he
  rw [F.isIntertwining, G.isIntertwining] at he
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr he

variable [Module.Finite ℂ U]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

include h in
/-- A source compact intertwiner with the prescribed primitive identity
evaluation spans the entire original compact source multiplicity space. -/
theorem planeOriginalSourceIntertwiner_scalar :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 0 < k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (vp vm : D)
      (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
      (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
      (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
      (T : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))
      (hTv : planeOriginalCompactEvaluation ρ (T v) = vp)
      (F : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)),
    ∃ a : ℂ, F = a • T := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  intro k hk v P vp vm Pp Pm hgen T hTv F
  let μ : Representation ℂ O₂ U := τ.comp planeOriginalPlaneCompactInclusion
  let hμ := hτ.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth
  let RU := planeGroupActionEquiv μ planeOriginalPlaneReflection
  let RD := planeGroupActionEquiv ρ planeOriginalPlaneReflection
  have hH (u : U) : ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance μ hμ planeOriginalCircleTangent u :=
    planeOriginalSource_cartan τ hτ u
  have hh (d : D) : ⁅planeH, d⁆ = -Complex.I •
      smoothLocallyFiniteDifferential h.isSmoothLocallyFinite planeOriginalCircleTangent d :=
    planeOriginalInducing_cartan ρ h d
  have hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆ :=
    plane_group_reflection_reverses_cartan μ hμ planeOriginalCircleTangent hH
      planeOriginalPlaneReflection planeOriginalPlaneReflection_adjoint
  let R := planeOriginalFibreRestriction ρ τ
  have hTjoint := plane_compactIntertwiner_joint μ ρ hμ h.isSmoothLocallyFinite
    planeOriginalCircleTangent hH hh planeOriginalPlaneReflection (R T)
  have hFjoint := plane_compactIntertwiner_joint μ ρ hμ h.isSmoothLocallyFinite
    planeOriginalCircleTangent hH hh planeOriginalPlaneReflection (R F)
  obtain ⟨a, ha⟩ := jointSourceMap_scalar RU RD hRU k hk v P vp vm Pp Pm hgen
    (R T).toLinearMap hTjoint hTv (R F).toLinearMap hFjoint
  refine ⟨a, planeOriginalFibreRestriction_injective ρ τ ?_⟩
  change R F = R (a • T)
  rw [map_smul]
  apply Representation.IntertwiningMap.ext
  exact ha

include h in
/-- The original source compact type occurs with multiplicity exactly one. -/
theorem planeOriginalSourceMultiplicity_one :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (k : ℕ) (hk : 0 < k) (v : U)
      (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
      (vp vm : D)
      (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
      (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
      (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤),
    Module.finrank ℂ (τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) = 1 := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro k hk v P vp vm Pp Pm hgen
  obtain ⟨T, hTv⟩ := exists_planeOriginalSourceOccurrence ρ h τ hτ k hk v P vp Pp
  have hT0 : T ≠ 0 := by
    intro he
    rw [he] at hTv
    exact Pp.ne_zero (by simpa using hTv.symm)
  have hspan : Submodule.span ℂ {T} = ⊤ := by
    apply top_unique
    intro F _
    obtain ⟨a, rfl⟩ := planeOriginalSourceIntertwiner_scalar ρ τ h hτ
      k hk v P vp vm Pp Pm hgen T hTv F
    exact (Submodule.span ℂ {T}).smul_mem a (Submodule.mem_span_singleton_self T)
  have hdim : Module.finrank ℂ (Submodule.span ℂ {T}) = 1 := finrank_span_singleton hT0
  have htop : Module.finrank ℂ
      (⊤ : Submodule ℂ (τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))) = 1 := by
    rw [← hspan]
    exact hdim
  simpa only [finrank_top] using htop

end ClassicalFPP.SectionFour.RealPlane
