import ClassicalFPP.RetainedParabolicCompactHaarInvariance
import ClassicalFPP.RetainedNormalizedParabolicHermitianForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct

open Langlands.RealCoveringGroups

namespace ClassicalFPP.CompactSections

attribute [local instance] LieRing.ofAssociativeRing

local instance parabolicCompactUnitaryRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance (priority := 25) parabolicCompactUnitaryModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance (priority := 25) parabolicCompactUnitaryScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance parabolicCompactUnitaryTangentFiniteDimensional {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable {G EG K EK P EP L EL R C V N W : Type*}
  [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [MeasurableMul K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
  [Group P] [TopologicalSpace P] [T2Space P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [SecondCountableTopology P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P]
  [Group L] [TopologicalSpace L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [Group C]

section Hermitian

variable [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => GroupLieAlgebra (Chart EG) G
local notation "𝔨" => GroupLieAlgebra (Chart EK) K
local notation "𝔭" => GroupLieAlgebra (Chart EP) P
local notation "𝔩" => GroupLieAlgebra (Chart EL) L

variable (a : P →* G) (ha : ContMDiff (Chart EP) (Chart EG) ∞ a)
  (u : K →* G) (hu : ContMDiff (Chart EK) (Chart EG) ∞ u)
  (i : C →* K) (ρ : Representation ℂ C V)
  (p : P →* L) (hp : ContMDiff (Chart EP) (Chart EL) ∞ p)

local notation "da" => LieGroups.homLieHom a ha
local notation "du" => LieGroups.homLieHom u hu
local notation "T" => smoothLocallyFinitePart (Chart EK) (coind i ρ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
omit [T2Space P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [FiniteDimensional ℝ EP] in
/-- An original parabolic and compact tangent splitting gives the mixed Haar
pairing, without a nondegenerate ambient Killing form. -/
theorem exists_invariantHaarPairing_of_original_mixed_split
    (hai : Function.Injective da)
    (iN : N →ₗ[ℝ] 𝔨) (iW : W →ₗ[ℝ] 𝔨)
    (rP : 𝔤 →ₗ[ℝ] 𝔭) (rW : 𝔤 →ₗ[ℝ] W)
    (rN : 𝔨 →ₗ[ℝ] N) (sW : 𝔨 →ₗ[ℝ] W)
    (hG : (da).toLinearMap.comp rP + ((du).toLinearMap.comp iW).comp rW = LinearMap.id)
    (hKsplit : iN.comp rN + iW.comp sW = LinearMap.id)
    (hPsplit : rP.comp (da).toLinearMap = LinearMap.id)
    (hW : rW.comp (du).toLinearMap = sW)
    (hGt : ∀ X, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 X) = 0)
    (hKt : ∀ X, LinearMap.trace ℝ 𝔨 (LieAlgebra.ad ℝ 𝔨 X) = 0)
    (hN : ∀ Z, rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW Z)).comp iN) = 0)
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (D₁ D₂ : 𝔭 → Module.End ℂ V)
    (hD : ∀ (Y : 𝔭) (v w : V), b (D₁ Y v) w + b v (D₂ Y w) =
      (LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y) : ℂ) * b v w) :
    let _ : AddCommGroup (T).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) (T).toSubmodule
    ∀ (A₁ A₂ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
    (_hCov₁ : ∀ k X v, (T).toRepresentation k (A₁ X v) =
      A₁ (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
    (_hCov₂ : ∀ k X v, (T).toRepresentation k (A₂ X v) =
      A₂ (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
    (_hK₁ : ∀ Z : 𝔨, A₁ (1 ⊗ₜ[ℝ] du Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
        (I := Chart EK) (coind i ρ)) Z)
    (_hK₂ : ∀ Z : 𝔨, A₂ (1 ⊗ₜ[ℝ] du Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
        (I := Chart EK) (coind i ρ)) Z)
    (_hP₁ : ∀ (Y : 𝔭) (v : (T).toSubmodule),
      (A₁ (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = D₁ Y (v.val.val 1))
    (_hP₂ : ∀ (Y : 𝔭) (v : (T).toSubmodule),
      (A₂ (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = D₂ Y (v.val.val 1)),
    ∃ H : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
      H.IsSymm ∧ (∀ k v w, H ((T).toRepresentation k v) ((T).toRepresentation k w) = H v w) ∧
      ∀ X v w, H (realLieAction A₁ X v) w + H v (realLieAction A₂ X w) = 0 := by
  intro _ A₁ A₂ hCov₁ hCov₂ hK₁ hK₂ hP₁ hP₂
  let Q := (da).range
  let e : 𝔭 ≃ₗ⁅ℝ⁆ Q := LieEquiv.ofInjective da hai
  have he (Y : Q) : da (e.symm Y) = (Y : 𝔤) :=
    congrArg Subtype.val (e.apply_symm_apply Y)
  let rQ := e.toLinearEquiv.toLinearMap.comp rP
  have hGQ : Q.incl.toLinearMap.comp rQ +
      ((du).toLinearMap.comp iW).comp rW = LinearMap.id := by
    apply LinearMap.ext
    intro X
    change (e (rP X) : 𝔤) + du (iW (rW X)) = X
    exact DFunLike.congr_fun hG X
  have hPQ : rQ.comp Q.incl.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro Y
    apply e.symm.injective
    change e.symm (e (rP (Y : 𝔤))) = e.symm Y
    rw [e.symm_apply_apply, ← he Y]
    exact DFunLike.congr_fun hPsplit (e.symm Y)
  let dQ (D : 𝔭 → Module.End ℂ V) (Y : Q) := D (e.symm Y)
  have hdQ (Y : Q) (v w : V) :
      b (dQ D₁ Y v) w + b v (dQ D₂ Y w) =
        (LinearMap.trace ℝ Q (LieAlgebra.ad ℝ Q Y) : ℂ) * b v w := by
    have h := hD (e.symm Y) v w
    rw [← LieAlgebra.conj_ad_apply e.symm, LinearMap.trace_conj'] at h
    exact h
  have hEval (D : 𝔭 → Module.End ℂ V)
      (A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
      (hCov : ∀ k X v, (T).toRepresentation k (A X v) =
        A (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
      (hK : ∀ Z : 𝔨, A (1 ⊗ₜ[ℝ] du Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Chart EK) (coind i ρ)) Z)
      (hP : ∀ (Y : 𝔭) (v : (T).toSubmodule),
        (A (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = D Y (v.val.val 1))
      (X : 𝔤) (v : (T).toSubmodule) (k : K) :
      let Y := LieGroups.lieAdjoint (I := Chart EG) (u k) X
      (A (1 ⊗ₜ[ℝ] X) v).val.val k = dQ D (rQ Y) (v.val.val k) +
        (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Chart EK) (coind i ρ)) (iW (rW Y)) ((T).toRepresentation k v)).val.val 1 := by
    intro Y
    have hY : (rQ Y : 𝔤) + du (iW (rW Y)) = Y := DFunLike.congr_fun hGQ Y
    have hX : complexifiedGroupAdjoint (I := Chart EG) u k (1 ⊗ₜ[ℝ] X) =
        (1 ⊗ₜ[ℝ] da (e.symm (rQ Y))) + (1 ⊗ₜ[ℝ] du (iW (rW Y))) := by
      rw [complexifiedGroupAdjoint_tmul, ← TensorProduct.tmul_add, he, hY]
    let π := (T).toRepresentation
    have hev (f : (T).toSubmodule) : (π k f).val.val 1 = f.val.val k := by
      change f.val.val (1 * k) = f.val.val k
      rw [one_mul]
    calc
      _ = (π k (A (1 ⊗ₜ[ℝ] X) v)).val.val 1 := (hev _).symm
      _ = (A (complexifiedGroupAdjoint (I := Chart EG) u k (1 ⊗ₜ[ℝ] X))
          (π k v)).val.val 1 :=
        congrArg (fun f : (T).toSubmodule ↦ f.val.val 1) (hCov k (1 ⊗ₜ[ℝ] X) v)
      _ = _ := by
        rw [hX, map_add, LinearMap.add_apply]
        change (A (1 ⊗ₜ[ℝ] da (e.symm (rQ Y))) (π k v)).val.val 1 +
          (A (1 ⊗ₜ[ℝ] du (iW (rW Y))) (π k v)).val.val 1 = _
        rw [hP, hK, hev]
  let A₀ (A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
      (X : 𝔤) (v : (T).toSubmodule) := A (1 ⊗ₜ[ℝ] X) v
  let bW := Module.finBasis ℝ W
  obtain ⟨H, hH, hsym, hHk, hHL⟩ :=
    exists_invariant_compactInductionHaarHermitianForm_of_mixed_adjoint_split
      (IG := Chart EG) (IK := Chart EK) (N := N) (W := W) u hu
      μ r hr hri Q iN iW rQ rW rN sW bW hGQ hKsplit hPQ hW hGt hKt hN
      (dQ D₁) (dQ D₂) b hb hdQ i ρ (A₀ A₁) (A₀ A₂)
      (hEval D₁ A₁ hCov₁ hK₁ hP₁) (hEval D₂ A₂ hCov₂ hK₂ hP₂)
  refine ⟨H, hH, hsym, hHk, ?_⟩
  intro X v w
  simp only [realLieAction_apply]
  exact hHL X v w

end Hermitian

end ClassicalFPP.CompactSections
