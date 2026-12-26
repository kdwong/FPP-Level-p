import ClassicalFPP.ParabolicCompactDerivatives
import ClassicalFPP.SectionSevenTensorParity
import ClassicalFPP.SectionSevenMackey

/-! The orientation involution preserves smooth compact-finite
sections and commutes with the complexified Lie algebra action. -/

noncomputable section
open Filter Module Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Topology Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Orientation

attribute [local instance 100] LieRing.ofAssociativeRing

theorem finite {K Y : Type*} [Group K] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ K Y} {χ : K →* ℤˣ} (T : Orientation χ ρ)
    {v : Y} (hv : v ∈ kFiniteVectors ρ) : T.op v ∈ kFiniteVectors ρ := by
  obtain ⟨S, h, fin⟩ := hv
  let _ := fin
  let R : Subrepresentation ρ :=
    ⟨S.toSubmodule.map T.op, by
      rintro k _ ⟨x, hx, rfl⟩
      refine ⟨signValue (χ k) • ρ k x, S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule k hx), ?_⟩
      rw [map_smul, T.twist, smul_smul, signValue_square, one_smul]⟩
  exact ⟨R, ⟨v, h, rfl⟩, inferInstanceAs (Module.Finite ℂ (S.toSubmodule.map T.op))⟩

variable {P K G E H V : Type} [Group P] [Group K] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
  {χ : G →* ℤˣ} (hχ : ∀ x, ∀ᶠ y in 𝓝 x, χ y = χ x)
  (T : Orientation (χ.comp p) σ) (hT : Continuous T.op)

local notation "F" => smoothCompactFiniteSections (IG := I) p k σ
local notation "T₀" => onSections p σ T

include hT hχ in
theorem stable (f : coindV p σ) (hf : f ∈ F) : (T₀).op f ∈ F := by
  refine ⟨fun x ↦ ?_, ((T₀).pull k).finite hf.2⟩
  let L : V →L[ℝ] V := ⟨(signValue (χ x) • T.op).restrictScalars ℝ,
    continuous_const.smul hT⟩
  have h : ContMDiff I 𝓘(ℝ, V) ∞ (L ∘ f.val) := L.contMDiff.comp hf.1
  apply (h x).congr_of_eventuallyEq
  filter_upwards [hχ x] with y hy
  change signValue (χ y) • T.op (f.val y) = signValue (χ x) • T.op (f.val y)
  rw [hy]

/-- The orientation operator on smooth compact-finite sections. -/
def smooth (hχ : ∀ x, ∀ᶠ y in 𝓝 x, χ y = χ x) (hT : Continuous T.op) :
    Orientation (V := (F).toSubmodule) (χ.comp k) (F).toRepresentation :=
  ((T₀).pull k).restrict (F) (stable (I := I) p k σ hχ T hT)

include hχ hT in
theorem derivative (f : coindV p σ) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f.val)
    (X : GroupLieAlgebra I G) (x : G) :
    rightTranslationDerivative I X ((T₀).op f).val x =
      signValue (χ x) • T.op (rightTranslationDerivative I X f.val x) := by
  let L : V →L[ℝ] V := ⟨(signValue (χ x) • T.op).restrictScalars ℝ, continuous_const.smul hT⟩
  have he : (fun a ↦ ((T₀).op f).val (x * a)) =ᶠ[𝓝 (1 : G)]
      L ∘ (fun a ↦ f.val (x * a)) := by
    filter_upwards [hχ 1] with a ha
    change signValue (χ (x * a)) • T.op (f.val (x*a)) = signValue (χ x) • T.op (f.val (x*a))
    rw [map_mul, ha, map_one, mul_one]
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ (fun a ↦ f.val (x * a)) := hf.comp contMDiff_mul_left
  have hd := mfderiv_comp_apply (1 : G) L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (hs.mdifferentiableAt (by simp)) X
  rw [L.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
  unfold rightTranslationDerivative mvfderiv
  rw [he.mfderiv_eq]
  exact hd

variable [FiniteDimensional ℝ E]
  (hσ : ∀ a, Continuous (σ a : V → V))

local notation "Ω" => smooth (I := I) p k σ T hχ hT
local notation "dπ" => smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ

/-- No additional term occurs on differentiation, since the
determinant sign is locally constant. -/
theorem commutes (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : (F).toSubmodule) :
    (Ω).op ((dπ) X f) = (dπ) X ((Ω).op f) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | tmul c x =>
    apply Subtype.ext
    apply Subtype.ext
    funext a
    change signValue (χ a) • T.op (((dπ) (c ⊗ₜ[ℝ] x) f).val.val a) = _
    rw [smoothCompactFiniteSectionsLieAction_tmul_apply,
      smoothCompactFiniteSectionsLieAction_tmul_apply, map_smul, smul_comm (signValue _) c]
    exact congrArg (fun v : V ↦ c • v) (derivative p σ hχ T hT f.val f.property.1 x a).symm

end ClassicalFPP.SectionSeven.Orientation
