import ClassicalFPP.OrdinaryCompactHaarPairing
import ClassicalFPP.SectionFourOriginalCompactSchemeDifferential
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.RetainedParabolicCompactPreservesUnitarity

/-! Compact Haar pairing on algebraic symplectic joint modules. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ComplexConjugate ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "K" => (pt ⟶ (KG).X)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P₀" => originalSymplecticCartanPair n
local notation "κ" => CompactRealPoints.pointHom (compactSymplecticCoordinateAlgebra n)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)

namespace SymplecticHaar

scoped instance : IsKilling ℝ spR := isKilling_sp
scoped instance : IsKilling ℂ (ℂ ⊗[ℝ] spR) := isKilling_complexification
scoped instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
scoped instance compactSpecSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n)))) :=
  (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
scoped instance : Smooth (KG).X.hom := compactSpecSmooth (n := n)
scoped instance : CompactSpace K := compactSpace_originalCompactRealPoints n

end SymplecticHaar

open scoped SymplecticHaar

variable (n) in
/-- The compact differential and the invariant form used in the Haar
pairing are independent of the chosen ordinary parabolic. -/
theorem originalSymplecticCompact_haarTangent_data :
    let hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
      realGroupHom_smooth (originalSymplecticCompactInclusion n)
    let u := LieGroups.homLieHom k₀ hk
    let 𝔤 := GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)
    let 𝔨 := GroupLieAlgebra (Chart KG) K
    Function.Injective u ∧
      (∀ Y : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 Y) = 0) ∧
      ∃ B : LinearMap.BilinForm ℝ 𝔨, B.IsSymm ∧ (∀ Y ≠ 0, 0 < B Y Y) ∧
        ∀ X Y Z : 𝔨, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆ := by
  intro hk u 𝔤 𝔨
  let : FiniteDimensional ℝ 𝔨 := by
    change FiniteDimensional ℝ (Fin (realPointsDimension (KG).X.left) → ℝ)
    infer_instance
  let : FiniteDimensional ℝ 𝔤 := by
    change FiniteDimensional ℝ (Fin (realPointsDimension (SpG).X.left) → ℝ)
    infer_instance
  let M := realSymplecticDefiningLieEquiv n
  have hu (Y : 𝔨) : M (u Y) = originalCompactRealTangent n Y :=
    originalSymplecticCompactInclusion_differential n Y
  have hui : Function.Injective u := by
    intro Y Z h
    apply originalCompactRealTangent_injective n
    rw [← hu, ← hu, h]
  have hfix (Y : 𝔨) : (P₀).theta (M (u Y)) = M (u Y) := by
    have hmem : originalCompactRealTangent n Y ∈ (originalCompactRealTangent n).range := ⟨Y, rfl⟩
    rw [originalCompactRealTangent_range] at hmem
    rw [hu]
    exact (mem_fixedLieSubalgebra _ _).mp hmem
  obtain ⟨hTrace, _, B, hBs, hBp, hBi⟩ := exists_cartanFixed_invariant_form_and_adjoint_traces
    (P₀).theta (P₀).isCartan (M.toLieHom.comp u) (M.injective.comp hui) hfix
  refine ⟨hui, ?_, B, hBs, hBp, hBi⟩
  intro Y
  have h := hTrace (M Y)
  rw [← LieAlgebra.conj_ad_apply M Y, LinearMap.trace_conj'] at h
  exact h

section CompactTransport

variable {C V R : Type} [Group C] [AddCommGroup V] [Module ℂ V]

local notation "𝔤₀" => GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)
local notation "M" => realSymplecticDefiningLieEquiv n
local notation "u" => LieGroups.homLieHom k₀ (realGroupHom_smooth (originalSymplecticCompactInclusion n))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Retain the evaluation identity supplied by transport to the compact realization. -/
private theorem compactAction_of_evaluation
    (i : C →* K) (σ : Representation ℂ C V) (X : Representations.{0} (P₀).pairCoordinates)
    (ev : X.V →ₗ[ℂ] V) (a : R → 𝔤₀) (D : R → Module.End ℂ V)
    (hP : ∀ Y v, ev (X.action (1 ⊗ₜ[ℝ] M (a Y)) v) = D Y (ev v)) :
    let π := (pointRepresentation X.coaction).comp κ
    let S := smoothLocallyFinitePart (Chart KG) (coind i σ)
    let _ : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    ∀ (e : Representation.Equiv π S.toRepresentation),
      (∀ v k, (e v).val.val k = ev (π k v)) →
      ∃ A : (ℂ ⊗[ℝ] 𝔤₀) →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule,
        (∀ Y v, e (X.action (1 ⊗ₜ[ℝ] Y) v) = realLieAction A ((M).symm Y) (e v)) ∧
        (∀ k Y w, S.toRepresentation k (A Y w) =
          A (complexifiedGroupAdjoint (I := Chart SpG) k₀ k Y) (S.toRepresentation k w)) ∧
        (∀ Y, A (1 ⊗ₜ[ℝ] u Y) =
          smoothLocallyFiniteDifferential
            (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart KG) (coind i σ)) Y) ∧
        (∀ Y (w : S.toSubmodule), (A (1 ⊗ₜ[ℝ] a Y) w).val.val 1 = D Y (w.val.val 1)) ∧
        ∀ v, (e v).val.val 1 = ev v := by
  intro π S _ e he
  have he₁ (v : X.V) : (e v).val.val 1 = ev v :=
    (he v 1).trans (congrArg ev (congrArg (fun f : Module.End ℂ X.V ↦ f v) (map_one π)))
  have hπAction := OrdinaryInduction.exists_smoothCompactLieAction
    (P := P₀) (IK := Chart KG) X i σ κ ev (originalCompactRealTangent n)
    (fun Y ↦ M (a Y)) D hP
    (CompactRealPoints.isSmoothLocallyFinite (compactSymplecticCoordinateAlgebra n) X.coaction)
    (originalCompactRealTangent_action n X) e he₁
  obtain ⟨Γ, hΓ, hc, hK, hpar, _⟩ := hπAction
  let L := complexificationLieEquiv (M)
  have ht (Y : 𝔤₀) : L (1 ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] M Y :=
    complexificationLieEquiv_tmul M 1 Y
  refine ⟨Γ.comp L.toLieHom, ?_, ?_, ?_, ?_, he₁⟩
  · intro Y v
    have hY := (ht ((M).symm Y)).trans
      (congrArg (fun z : spR ↦ (1 : ℂ) ⊗ₜ[ℝ] z) ((M).apply_symm_apply Y))
    exact (hΓ (1 ⊗ₜ[ℝ] Y) v).trans (congrArg (fun z ↦ Γ z (e v)) hY.symm)
  · intro k Y w
    exact (hc k (L Y) w).trans
      (congrArg (fun z ↦ Γ z (S.toRepresentation k w))
        (originalSymplecticCompactInclusion_adjoint n k Y).symm)
  · intro Y
    have hY := (ht (u Y)).trans (congrArg (fun z : spR ↦ (1 : ℂ) ⊗ₜ[ℝ] z)
      (originalSymplecticCompactInclusion_differential n Y))
    exact LinearMap.ext fun w ↦ (congrArg (fun z ↦ Γ z w) hY).trans (hK Y w)
  · intro Y w
    exact (congrArg (fun z ↦ (Γ z w).val.val 1) (ht (a Y))).trans (hpar Y w)

variable {P EP Λ : Type} [Group P] [TopologicalSpace P]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P] [Neg Λ]

local notation "𝔭₀" => GroupLieAlgebra 𝓘(ℝ, EP) P

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed trace identity gives the opposite pairing for a family
of algebraic joint modules with a common compact realization. -/
theorem symplectic_oppositeHaarPairing_of_evaluation
    (p : P →* (pt ⟶ (SpG).X)) (hp : ContMDiff 𝓘(ℝ, EP) (Chart SpG) ∞ p)
    (hai : Function.Injective (LieGroups.homLieHom p hp))
    (hspan : (LieGroups.homLieHom p hp).toLinearMap.range ⊔ (u).toLinearMap.range = ⊤)
    (i : C →* K) (σ : Representation ℂ C V)
    (X : Λ → Representations.{0} (P₀).pairCoordinates) (ev : ∀ t, (X t).V →ₗ[ℂ] V)
    (ν : Λ) [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    («μ» : Measure K) [IsFiniteMeasure «μ»] [Measure.IsOpenPosMeasure «μ»]
    [Measure.IsMulLeftInvariant «μ»] [Measure.IsMulRightInvariant «μ»]
    (B₀ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs₀ : B₀.IsSymm) (hp₀ : ∀ v ≠ 0, 0 < (B₀ v v).re)
    (D : Λ → 𝔭₀ → Module.End ℂ V)
    (hD : ∀ Y v w, B₀ (D ν Y v) w + B₀ v (D (-ν) Y w) =
      (LinearMap.trace ℝ 𝔭₀ (LieAlgebra.ad ℝ 𝔭₀ Y) : ℂ) * B₀ v w)
    (hP : ∀ t Y v, ev t ((X t).action (1 ⊗ₜ[ℝ] M (LieGroups.homLieHom p hp Y)) v) =
      D t Y (ev t v))
    (hE : ∀ t,
      let π := (pointRepresentation (X t).coaction).comp κ
      let S := smoothLocallyFinitePart (Chart KG) (coind i σ)
      ∃ e : Representation.Equiv π S.toRepresentation, ∀ v k, (e v).val.val k = ev t (π k v)) :
    let X_neg := X (-ν)
    let X_pos := X ν
    let π_neg := (pointRepresentation X_neg.coaction).comp κ
    let π_pos := (pointRepresentation X_pos.coaction).comp κ
    ∃ (B : X_neg.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ) (H : X_pos.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ)
      (E : Representation.Equiv π_pos π_neg),
      (∀ v w, B v w = ∫ k, B₀ (ev (-ν) (π_neg k v)) (ev ν (π_pos k w)) ∂ «μ») ∧
      B.SeparatingLeft ∧ (∀ k v w, B (π_neg k v) (π_pos k w) = B v w) ∧
      (∀ (Y : spR) v w,
        B (X_neg.action (1 ⊗ₜ[ℝ] Y) v) w + B v (X_pos.action (1 ⊗ₜ[ℝ] Y) w) = 0) ∧
      H.IsSymm ∧ (∀ v ≠ 0, 0 < (H v v).re) ∧
      (∀ k v w, H (π_pos k v) (π_pos k w) = H v w) ∧
      (∀ v, ev (-ν) (E v) = ev ν v) ∧ ∀ v w, B (E v) w = H v w := by
  intro X_neg X_pos π_neg π_pos
  let a := LieGroups.homLieHom p hp
  obtain ⟨e₁, he₁⟩ := hE (-ν)
  obtain ⟨e₂, he₂⟩ := hE ν
  have hnegAction := compactAction_of_evaluation (n := n)
    i σ X_neg (ev (-ν)) a (D (-ν)) (hP (-ν)) e₁ he₁
  obtain ⟨A₁, h₁, hc₁, hk₁, hp₁, hv₁⟩ := hnegAction
  have hposAction := compactAction_of_evaluation (n := n)
    i σ X_pos (ev ν) a (D ν) (hP ν) e₂ he₂
  obtain ⟨A₂, h₂, hc₂, hk₂, hp₂, hv₂⟩ := hposAction
  have hrev (Y : 𝔭₀) (v w : V) : B₀ (D (-ν) Y v) w + B₀ v (D ν Y w) =
      (LinearMap.trace ℝ 𝔭₀ (LieAlgebra.ad ℝ 𝔭₀ Y) : ℂ) * B₀ v w := by
    have h := congrArg (starRingEnd ℂ) (hD Y w v)
    rw [map_add, map_mul, Complex.conj_ofReal, hs₀.eq, hs₀.eq, hs₀.eq, add_comm] at h
    exact h
  have htangentPairing := originalSymplecticCompact_haarTangent_data n
  obtain ⟨hui, hGt, B, hBs, hBp, hBi⟩ := htangentPairing
  let r₀ := generalLinearRealPointHom (SpG).X.left (n + n)
    (bilinearStabilizerInclusion (symplecticFormMatrix ℝ n))
  have hcompactForm := exists_invariantHaarPairing_parabolicCompact_of_mixed
    p hp k₀ (realGroupHom_smooth (originalSymplecticCompactInclusion n)) i σ hai hui hspan
    hGt B hBs hBp hBi «μ» r₀ (realSymplecticDefiningMatrix_smooth n)
    (realSymplecticDefiningMatrix_differential_injective n) B₀ hs₀ (D (-ν)) (D ν) hrev
    A₁ A₂ hc₁ hc₂ hk₁ hk₂ hp₁ hp₂
  obtain ⟨H₀, hH₀, hsH, hKH, hLH⟩ := hcompactForm
  have hL (Y : spR) (v : X_neg.V) (w : X_pos.V) :
      H₀ (e₁ (X_neg.action (1 ⊗ₜ[ℝ] Y) v)) (e₂ w) +
        H₀ (e₁ v) (e₂ (X_pos.action (1 ⊗ₜ[ℝ] Y) w)) = 0 := by
    exact (congrArg₂ (· + ·)
      (congrArg (fun z ↦ H₀ z (e₂ w)) (h₁ Y v))
      (congrArg (fun z ↦ H₀ (e₁ v) z) (h₂ Y w))).trans (hLH ((M).symm Y) (e₁ v) (e₂ w))
  have halgebraicForm :=
    OrdinaryInduction.exists_ordinaryMixedPairing_of_compactHaar (P := P₀) («K» := K) (IK := Chart KG)
      X_neg X_pos κ (ev (-ν)) (ev ν) i σ «μ» B₀ hp₀ e₁ e₂ he₁ he₂ H₀ hH₀ hsH hKH hL
  obtain ⟨B', H, hB', hsB', hkB', hlB', hh, hposH, hkH, hnorm⟩ := halgebraicForm
  refine ⟨B', H, e₂.trans e₁.symm, hB', hsB', hkB', hlB', hh, hposH, hkH, ?_, hnorm⟩
  intro v
  change ev (-ν) (e₁.symm (e₂ v)) = ev ν v
  rw [← hv₁, Representation.Equiv.apply_symm_apply, hv₂]

end CompactTransport

end ClassicalFPP.SectionFour
