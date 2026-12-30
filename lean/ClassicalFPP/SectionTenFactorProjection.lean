import ClassicalFPP.SectionTenFactorCenter
import ClassicalFPP.LowestWeightCentralCharacter

/-! Restriction of the Harish–Chandra homomorphism along a direct factor. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open private ClassicalFPP.PositiveCartan.disjoint_cartan_opposite_terms from
  ClassicalFPP.LowestWeightCentralCharacter
open private Langlands.RealCoveringGroups.cartan_enveloping_inclusion_injective from
  LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjection

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

variable {L N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (C : PositiveCartan L) (B : PositiveCartan N)

private abbrev terms : Submodule ℂ (U L) :=
  Submodule.span ℂ {a : U L | ∃ (X : positiveRootSubalgebra C.h C.positiveElement) (v : U L),
    a = ι X.val * v}

private theorem congruence (z : C.Center) :
    z.val - inc C.h.incl (C.oppositeProjection z) ∈ terms C :=
  (existsUnique_opposite_harishChandra_projection_positive C.h C.positiveElement
    C.regular).exists.choose_spec z

/-- A one-sided congruence suffices to identify the projected element. -/
theorem projection_unique (z : C.Center) (u : U C.h)
    (h : z.val - inc C.h.incl u ∈ terms C) : C.oppositeProjection z = u := by
  let i := inc C.h.incl
  have he : i (C.oppositeProjection z - u) ∈ terms C := by
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using (terms C).sub_mem h (congruence C z)
  have hzero := Submodule.disjoint_def.mp (ClassicalFPP.PositiveCartan.disjoint_cartan_opposite_terms C)
    (i (C.oppositeProjection z - u)) ⟨C.oppositeProjection z - u,rfl⟩ (Submodule.mem_sup_left he)
  rw [map_sub,sub_eq_zero] at hzero
  exact Langlands.RealCoveringGroups.cartan_enveloping_inclusion_injective C.h hzero

variable (f : L →ₗ⁅ℂ⁆ N) (hf : SpansWithCentralizer f) (j : C.h →ₗ⁅ℂ⁆ B.h)
  (he : ∀ x : C.h, f x.val = (j x).val)
  (hp : ∀ x : positiveRootSubalgebra C.h C.positiveElement,
    f x.val ∈ positiveRootSubalgebra B.h B.positiveElement)

include hp in
private theorem map_terms {u : U L} (hu : u ∈ terms C) : inc f u ∈ terms B := by
  refine Submodule.span_induction (p := fun x _ ↦ inc f x ∈ terms B) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x,v,rfl⟩
    rw [map_mul,TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact Submodule.subset_span (s := {a : U N | ∃ (y : positiveRootSubalgebra B.h
      B.positiveElement) (w : U N), a = ι y.val * w}) ⟨⟨_,hp x⟩,inc f v,rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro t x _ hx; rw [map_smul]; exact Submodule.smul_mem _ t hx

include he hp in
theorem projection_comp :
    B.oppositeProjection.comp (centerInclusion f hf) = (inc j).comp C.oppositeProjection := by
  have hi : (inc f).comp (inc C.h.incl) = (inc B.h.incl).comp (inc j) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    congr 1
    exact LieHom.ext he
  apply AlgHom.ext
  intro z
  apply projection_unique B (centerInclusion f hf z)
  have hz := map_terms C B f hp (congruence C z)
  rw [map_sub,show inc f (inc C.h.incl (C.oppositeProjection z)) =
    inc B.h.incl (inc j (C.oppositeProjection z)) from DFunLike.congr_fun hi _] at hz
  exact hz

include he hp in
theorem character_comp (μ : Module.Dual ℂ C.h) (ν : Module.Dual ℂ B.h)
    (h : ∀ x, (ν + B.rho) (j x) = (μ + C.rho) x) :
    (B.centralCharacter ν).comp (centerInclusion f hf) = C.centralCharacter μ := by
  have hv : (cartanEnvelopingEvaluation (ν + B.rho)).comp (inc j) =
      cartanEnvelopingEvaluation (μ + C.rho) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change cartanEnvelopingEvaluation (ν + B.rho) (inc j (ι x)) =
      cartanEnvelopingEvaluation (μ + C.rho) (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,cartanEnvelopingEvaluation_ι,
      cartanEnvelopingEvaluation_ι]
    exact h x
  change ((cartanEnvelopingEvaluation (ν + B.rho)).comp B.oppositeProjection).comp _ =
    (cartanEnvelopingEvaluation (μ + C.rho)).comp C.oppositeProjection
  rw [AlgHom.comp_assoc,projection_comp C B f hf j he hp,← AlgHom.comp_assoc,hv]

end ClassicalFPP.SectionTen
