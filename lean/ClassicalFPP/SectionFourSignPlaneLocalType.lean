import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalSourceMultiplicity
import ClassicalFPP.SectionFourPlaneVk
import ClassicalFPP.SectionFourPlaneLowestCircle
import ClassicalFPP.SectionFourTrivialAlgebraicFactors
import ClassicalFPP.ExteriorGradingSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The plane–line compact branch in the moving-sign case. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance localTypeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance localTypeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

/-- The Cartan eigenvalues for circle degrees from minus two to two.
The Cartan element of the compact `sl₂` triple has twice the circle degree. -/
def signPlaneCartanWeights : Set ℂ :=
  {z | ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ z = 2 * (d : ℂ)}

/-- A rotation has two opposite weights on the defining space, and its
determinant has weight zero. The Cartan weights on the tensor of two
exterior powers therefore lie in the moving-sign interval. -/
theorem signPlaneCartanWeights_exteriorTensor
    {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) (A : Module.End ℂ V) (i_pos i_neg : I)
    (hA : ∀ i, A (b i) =
      ((if i = i_pos then (2 : ℂ) else 0) - (if i = i_neg then 2 else 0)) • b i)
    (a c : ℕ) :
    let T : Module.End ℂ ((⋀[ℂ]^a V) ⊗[ℂ] (⋀[ℂ]^c V)) :=
      (LieCochain.exteriorAction A a).rTensor _ +
        (LieCochain.exteriorAction A c).lTensor _
    (⨆ z ∈ signPlaneCartanWeights,
      Module.End.eigenspace (M := (⋀[ℂ]^a V) ⊗[ℂ] (⋀[ℂ]^c V)) T z) = ⊤ := by
  classical
  intro T
  let B := (b.exteriorPower a).tensorProduct (b.exteriorPower c)
  let w (i : I) : ℂ := (if i = i_pos then 2 else 0) - (if i = i_neg then 2 else 0)
  have hw (S : Finset I) :
      (∑ i ∈ S, w i) = 2 * ((if i_pos ∈ S then (1 : ℂ) else 0) - (if i_neg ∈ S then 1 else 0)) := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨⟨S, U⟩, rfl⟩
  let z := (∑ i ∈ S.val, w i) + (∑ i ∈ U.val, w i)
  have hz : z ∈ signPlaneCartanWeights := by
    dsimp only [z]
    rw [hw, hw]
    let d : ℤ := (if i_pos ∈ S.val then 1 else 0) - (if i_neg ∈ S.val then 1 else 0) +
      (if i_pos ∈ U.val then 1 else 0) - (if i_neg ∈ U.val then 1 else 0)
    refine ⟨d, ?_, ?_, ?_⟩
    · dsimp [d]
      split_ifs <;> omega
    · dsimp [d]
      split_ifs <;> omega
    · dsimp [d]
      push_cast
      ring
  apply Submodule.mem_iSup_of_mem z
  apply Submodule.mem_iSup_of_mem hz
  rw [Module.End.mem_eigenspace_iff, Module.Basis.tensorProduct_apply']
  change T (b.exteriorPower a S ⊗ₜ[ℂ] b.exteriorPower c U) = _
  simp only [T, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LieCochain.exteriorAction_eigenbasis A b w hA,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, ← add_smul, z]

/-- A compact factor obtained by an equivariant projection inherits the
same bound on its Cartan spectrum. -/
theorem signPlaneCartanWeights_of_surjective
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ U) (B : Module.End ℂ V) (q : U →ₗ[ℂ] V)
    (hq : Function.Surjective q) (hqA : q.comp A = B.comp q)
    (hA : (⨆ z ∈ signPlaneCartanWeights, Module.End.eigenspace A z) = ⊤) :
    (⨆ z ∈ signPlaneCartanWeights, Module.End.eigenspace B z) = ⊤ := by
  apply top_unique
  rw [← LinearMap.range_eq_top.mpr hq, ← Submodule.map_top, ← hA, Submodule.map_iSup]
  refine iSup_le fun z ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hz ↦ ?_
  apply le_trans _ (le_iSup_of_le z (le_iSup_of_le hz le_rfl))
  rintro _ ⟨u, hu, rfl⟩
  have hu' := Module.End.mem_eigenspace_iff.mp hu
  apply Module.End.mem_eigenspace_iff.mpr
  calc
    B (q u) = q (A u) := (LinearMap.congr_fun hqA u).symm
    _ = z • q u := by rw [hu', map_smul]

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ O₂ D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)

include h in
/-- A compact type with circle spectrum in the indicated interval can
contribute to the inducing fibre of a discrete plane of degree two only
if it contains a primitive vector of circle degree two. -/
theorem signPlanePrimitive_of_fibreIntertwiner
    (hD : HasLowestPlaneCircleWeight (D := D) 2)
    (F : Representation.IntertwiningMap (τ.comp planeOriginalPlaneCompactInclusion) ρ)
    (hF : F ≠ 0) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    let T := LieModule.toEnd ℂ compactLie U cartanH
    (⨆ z ∈ signPlaneCartanWeights, Module.End.eigenspace T z) = ⊤ →
      ∃ v : U, compact_sl2.HasPrimitiveVectorWith v (2 * (2 : ℂ)) ∧ F v ≠ 0 := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro T hspan
  let μ := τ.comp planeOriginalPlaneCompactInclusion
  let hμ := hτ.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth
  let R := planeGroupActionEquiv μ planeOriginalPlaneReflection
  let S := planeGroupActionEquiv ρ planeOriginalPlaneReflection
  have hH (u : U) : ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance μ hμ planeOriginalCircleTangent u :=
    planeOriginalSource_cartan τ hτ u
  have hh (d : D) : ⁅planeH, d⁆ = -Complex.I •
      smoothLocallyFiniteDifferential h.isSmoothLocallyFinite planeOriginalCircleTangent d :=
    planeOriginalInducing_cartan ρ h d
  have hR := plane_group_reflection_reverses_cartan μ hμ planeOriginalCircleTangent hH
    planeOriginalPlaneReflection planeOriginalPlaneReflection_adjoint
  have hJ := plane_compactIntertwiner_joint μ ρ hμ h.isSmoothLocallyFinite
    planeOriginalCircleTangent hH hh planeOriginalPlaneReflection F
  have hex : ∃ z ∈ signPlaneCartanWeights, ∃ u ∈ Module.End.eigenspace T z, F u ≠ 0 := by
    by_contra! hz
    have hker : (⊤ : Submodule ℂ U) ≤ F.toLinearMap.ker := by
      rw [← hspan]
      exact iSup_le fun z ↦ iSup_le fun hz' u hu ↦ LinearMap.mem_ker.mpr (hz z hz' u hu)
    apply hF
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    exact LinearMap.mem_ker.mp (hker (Submodule.mem_top : u ∈ (⊤ : Submodule ℂ U)))
  obtain ⟨z, ⟨d, hd₁, hd₂, rfl⟩, u, hu, hFu⟩ := hex
  have hu' : ⁅cartanH, u⁆ = (2 * (d : ℂ)) • u := Module.End.mem_eigenspace_iff.mp hu
  have hFu' : ⁅planeH, F u⁆ = (d : ℂ) • F u := by
    apply smul_right_injective D (show (2 : ℂ) ≠ 0 by norm_num)
    have hc := hJ.1 u
    rw [hu', F.toLinearMap.map_smul, mul_smul] at hc
    exact hc.symm
  have hd : d = 2 ∨ d = -2 := by
    by_contra! hn
    exact hFu (hD.2 d (by omega) (by omega) _ hFu')
  have hpos : ∃ v : U, ⁅cartanH, v⁆ = (2 * (2 : ℂ)) • v ∧ F v ≠ 0 := by
    rcases hd with rfl | rfl
    · exact ⟨u, by simpa using hu', hFu⟩
    · refine ⟨R u, ?_, ?_⟩
      · have he := hR u
        rw [hu', map_smul, Int.cast_neg, Int.cast_ofNat, mul_neg, neg_smul] at he
        exact (neg_injective he).symm
      · have he : F (R u) = S (F u) := hJ.2 u
        rw [he]
        exact fun hz ↦ hFu (S.injective (hz.trans S.map_zero.symm))
  obtain ⟨v, hv, hFv⟩ := hpos
  have h6 : (6 : ℂ) ∉ signPlaneCartanWeights := by
    rintro ⟨a, _, ha, he⟩
    have he' : (6 : ℤ) = 2 * a := by exact_mod_cast he
    omega
  have hdis := (Module.End.eigenspaces_iSupIndep T).disjoint_biSup h6
  rw [hspan, disjoint_top] at hdis
  have he : ⁅raisingE, v⁆ ∈ Module.End.eigenspace T (6 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    change ⁅cartanH, ⁅raisingE, v⁆⁆ = (6 : ℂ) • ⁅raisingE, v⁆
    rw [leibniz_lie, compact_sl2.lie_h_e_smul ℂ, smul_lie, hv, lie_smul]
    module
  rw [hdis, Submodule.mem_bot] at he
  exact ⟨v, ⟨fun hz ↦ hFv (by simpa [hz]), hv, he⟩, hFv⟩

variable [Representation.IsIrreducible τ]

include h in
/-- An occurring plane–line branch in the moving-sign range has the
degree-two compact type. The degree-four transition is outside this range. -/
theorem signPlaneLocalType_eq_V2
    (hD : HasLowestPlaneCircleWeight (D := D) 2)
    (F : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) (hF : F ≠ 0) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    (⨆ z ∈ signPlaneCartanWeights,
      Module.End.eigenspace (LieModule.toEnd ℂ compactLie U cartanH) z) = ⊤ →
    ∃ e : U ≃ₗ[ℂ] (planeVkWitness 2).constituent.toSubmodule,
      ∀ g x, e (τ g x) = planeVk 2 g (e x) := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro hspan
  let φ := planeOriginalFibreRestriction ρ τ F
  have hφ : φ ≠ 0 := fun hz ↦
    hF (planeOriginalFibreRestriction_injective ρ τ (hz.trans (map_zero _).symm))
  obtain ⟨v, hv, _⟩ := signPlanePrimitive_of_fibreIntertwiner ρ h τ hτ hD φ hφ hspan
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  have hdim : Module.finrank ℂ U = 2 * 2 + 1 :=
    TauCeti.finrank_eq_of_hasPrimitiveVectorWith_of_eq_top compact_sl2_spans
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hv)
  exact planeVk_equiv_of_finrank τ hτ 2 hdim

set_option maxHeartbeats 1800000 in
include h in
/-- For a contributing branch of the moving-sign type, a factor
normalized on the degree-two type is the identity on the entire branch
multiplicity. The source and target are in the same compact realization. -/
theorem signPlaneLocalType_identity_of_normalization
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (hD : HasLowestPlaneCircleWeight (D := D) 2)
    (A : (planeOriginalSpecialOrthogonalInduction ρ).IntertwiningMap
      (planeOriginalSpecialOrthogonalInduction ρ))
    (F : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))
    (hF : F ≠ 0) (hAF : A.comp F = F) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    (⨆ z ∈ signPlaneCartanWeights,
      Module.End.eigenspace (LieModule.toEnd ℂ compactLie U cartanH) z) = ⊤ →
    IntertwiningMap.llcomp τ _ _ A = LinearMap.id := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro hspan
  let φ := planeOriginalFibreRestriction ρ τ F
  have hφ : φ ≠ 0 := fun hz ↦
    hF (planeOriginalFibreRestriction_injective ρ τ (hz.trans (map_zero _).symm))
  obtain ⟨v, hv, _⟩ := signPlanePrimitive_of_fibreIntertwiner ρ h τ hτ hD φ hφ hspan
  obtain ⟨vp, vm, hp, hm, hgen⟩ :=
    exists_planeOriginalPrimitiveGenerators ρ h 2 (by decide) hD
  have hdim := planeOriginalSourceMultiplicity_one ρ τ h hτ 2 (by decide)
    v (by simpa using hv) vp vm hp hm hgen
  apply LinearMap.ext
  intro G
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' F hF).mp hdim G
  rw [map_smul, LinearMap.id_apply]
  exact congrArg (fun f ↦ c • f) hAF

include h in
/-- The normalized factor is injective on the degree-two multiplicity
of every contributing plane--line branch. -/
theorem signPlaneLocalType_injective_of_normalization
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (hD : HasLowestPlaneCircleWeight (D := D) 2)
    (A : (planeOriginalSpecialOrthogonalInduction ρ).IntertwiningMap
      (planeOriginalSpecialOrthogonalInduction ρ))
    (F : τ.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))
    (hF : F ≠ 0) (hAF : A.comp F = F) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    (⨆ z ∈ signPlaneCartanWeights,
      Module.End.eigenspace (LieModule.toEnd ℂ compactLie U cartanH) z) = ⊤ →
    Function.Injective (IntertwiningMap.llcomp τ _ _ A) := by
  intro hspan
  rw [signPlaneLocalType_identity_of_normalization ρ h τ hτ hD A F hF hAF hspan]
  exact Function.injective_id

end ClassicalFPP.SectionFour.RealPlane
