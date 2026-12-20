import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.CompactSections

variable {C K E H U V W : Type*} [Group C] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (i : C →* K)

private local instance compactMapPartGroup (ρ : Representation ℂ C V) :
    AddCommGroup (smoothLocallyFinitePart I (coind i ρ)).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- Postcomposition on the smooth compact-finite induced spaces, linear in the coefficient map. -/
def compactInducedMap (ρ : Representation ℂ C V) (τ : Representation ℂ C W) :
    Representation.IntertwiningMap ρ τ →ₗ[ℂ]
      Representation.IntertwiningMap
        (smoothLocallyFinitePart I (coind i ρ)).toRepresentation
        (smoothLocallyFinitePart I (coind i τ)).toRepresentation where
  toFun F := smoothLocallyFinitePartMap I (coindMap i F)
  map_add' _ _ := by ext f k; rfl
  map_smul' _ _ := by ext f k; rfl

@[simp]
theorem compactInducedMap_apply
    {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (F : Representation.IntertwiningMap ρ τ)
    (f : (smoothLocallyFinitePart I (coind i ρ)).toSubmodule) (k : K) :
    (compactInducedMap (I := I) i ρ τ F f).val.val k = F (f.val.val k) := rfl

@[simp]
theorem compactInducedMap_id (ρ : Representation ℂ C V) :
    compactInducedMap (I := I) i ρ ρ (Representation.IntertwiningMap.id ρ) =
      Representation.IntertwiningMap.id (smoothLocallyFinitePart I (coind i ρ)).toRepresentation := by
  ext f k
  rfl

@[simp]
theorem compactInducedMap_comp
    {ρ : Representation ℂ C U} {τ : Representation ℂ C V} {π : Representation ℂ C W}
    (F : Representation.IntertwiningMap τ π) (G : Representation.IntertwiningMap ρ τ) :
    compactInducedMap (I := I) i ρ π (F.comp G) =
      (compactInducedMap (I := I) i τ π F).comp (compactInducedMap (I := I) i ρ τ G) := by
  ext f k
  rfl

/-- Surjective identity evaluation makes compact induction faithful on coefficient maps. -/
theorem compactInducedMap_injective
    (ρ : Representation ℂ C V) (τ : Representation ℂ C W)
    (hE : Function.Surjective
      (fun f : (smoothLocallyFinitePart I (coind i ρ)).toSubmodule ↦ f.val.val 1)) :
    Function.Injective (compactInducedMap (I := I) i ρ τ) := by
  intro F G h
  ext v
  obtain ⟨f, hf⟩ := hE v
  change f.val.val 1 = v at hf
  have he := congrArg (fun T : Representation.IntertwiningMap
    (smoothLocallyFinitePart I (coind i ρ)).toRepresentation
    (smoothLocallyFinitePart I (coind i τ)).toRepresentation ↦ (T f).val.val 1) h
  change F (f.val.val 1) = G (f.val.val 1) at he
  rwa [hf] at he

/-- An inducing isometry preserves the integral pairings on the common compact spaces. -/
theorem compactInducedMap_pairing [MeasurableSpace K]
    {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (F : Representation.IntertwiningMap ρ τ) (μ : MeasureTheory.Measure K)
    (bV : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (bW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hb : ∀ v w, bW (F v) (F w) = bV v w)
    (HV : (smoothLocallyFinitePart I (coind i ρ)).toSubmodule →ₗ⋆[ℂ]
      (smoothLocallyFinitePart I (coind i ρ)).toSubmodule →ₗ[ℂ] ℂ)
    (HW : (smoothLocallyFinitePart I (coind i τ)).toSubmodule →ₗ⋆[ℂ]
      (smoothLocallyFinitePart I (coind i τ)).toSubmodule →ₗ[ℂ] ℂ)
    (hV : ∀ f g, HV f g = ∫ k, bV (f.val.val k) (g.val.val k) ∂μ)
    (hW : ∀ f g, HW f g = ∫ k, bW (f.val.val k) (g.val.val k) ∂μ) :
    ∀ f g, HW (compactInducedMap (I := I) i ρ τ F f)
      (compactInducedMap (I := I) i ρ τ F g) = HV f g := by
  intro f g
  rw [hW, hV]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun k ↦ hb (f.val.val k) (g.val.val k))

end ClassicalFPP.CompactSections
