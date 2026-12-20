import ClassicalFPP.CentralShiftPolynomial
import ClassicalFPP.PositiveRootSubalgebraSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterCovariance

/-! Transport of Harish--Chandra characters between complex Cartans. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U(" a ")" => UniversalEnvelopingAlgebra ℂ a
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
private def positiveLeftSpan
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (n : LieSubalgebra ℂ g) : Submodule ℂ U(g) :=
  Submodule.span ℂ {u | ∃ (X : n) (v : U(g)), u = ι X.val * v}

private theorem envelopingMap_mem_positiveSpan
    {g g' : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
    (f : g ≃ₗ⁅ℂ⁆ g') {n : LieSubalgebra ℂ g} {n' : LieSubalgebra ℂ g'}
    (hf : ∀ X : n, f X.val ∈ n') {u : U(g)} (hu : u ∈ positiveLeftSpan n) :
    Umap f u ∈ positiveLeftSpan n' := by
  refine Submodule.span_induction (p := fun x _ ↦ Umap f x ∈ positiveLeftSpan n') ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨X, v, rfl⟩
    rw [map_mul, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    exact (Submodule.subset_span (s := {u | ∃ (X : n') (v : U(g')), u = ι X.val * v}))
      ⟨⟨f X.val, hf X⟩, Umap f v, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- Transport of the half-sum of the positive roots under a
weight-preserving bijection of roots and its map on Cartan elements. -/
theorem rho_eval_transport
    {g g' : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [LieRing g'] [LieAlgebra ℂ g'] [FiniteDimensional ℂ g'] [IsKilling ℂ g']
    (C : PositiveCartan g) (C' : PositiveCartan g')
    (F : C.h.root ≃ C'.h.root) (e : C.h → C'.h)
    (he : e C.positiveElement = C'.positiveElement)
    (hF : ∀ (α : C.h.root) (X : C.h), (F α).1 (e X) = α.1 X)
    (X : C.h) : C'.rho (e X) = C.rho X := by
  classical
  simp only [rho, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, Finset.sum_filter]
  congr 1
  symm
  apply Fintype.sum_equiv F
  intro α
  rw [← he, hF α C.positiveElement]
  by_cases hα : 0 < (α.1 C.positiveElement).re
  · simp only [if_pos hα]
    exact (hF α X).symm
  · simp only [if_neg hα, LinearMap.zero_apply]

/-- A Lie equivalence carrying the Cartan and positive root algebra
to the specified ones transports the Harish--Chandra character by
its map on the enveloping centres. The evaluating weights include
the respective positive half-sums. -/
theorem centralCharacter_comp_centerMap_of_shiftedWeight
    {g g' : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [LieRing g'] [LieAlgebra ℂ g'] [FiniteDimensional ℂ g'] [IsKilling ℂ g']
    (C : PositiveCartan g) (C' : PositiveCartan g')
    (f : g ≃ₗ⁅ℂ⁆ g') (e : C.h ≃ₗ⁅ℂ⁆ C'.h)
    (he : ∀ X : C.h, f X.val = (e X).val)
    (hn : ∀ X : positiveRootSubalgebra C.h C.positiveElement,
      f X.val ∈ positiveRootSubalgebra C'.h C'.positiveElement)
    (lam : Module.Dual ℂ C.h) (lam' : Module.Dual ℂ C'.h)
    (hweight : ∀ X : C.h, (lam' + C'.rho) (e X) = (lam + C.rho) X) :
    (C'.centralCharacter lam').comp (envelopingCenterMapOfLieEquiv f) = C.centralCharacter lam := by
  let A := (Umap f).toAlgHom
  let B := (Umap e).toAlgHom
  have hinc : A.comp (inc C.h.incl) = (inc C'.h.incl).comp B := by
    dsimp only [A, B]
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    congr 1
    exact LieHom.ext he
  let q := B.comp (C.oppositeProjection.comp (envelopingCenterMapOfLieEquiv f.symm))
  have hq (z : C'.Center) :
      z.val - inc C'.h.incl (q z) ∈ positiveLeftSpan (positiveRootSubalgebra C'.h C'.positiveElement) := by
    let z' := envelopingCenterMapOfLieEquiv f.symm z
    have hp := (existsUnique_opposite_harishChandra_projection_positive
      C.h C.positiveElement C.regular).exists.choose_spec z'
    change z'.val - inc C.h.incl (C.oppositeProjection z') ∈
      positiveLeftSpan (positiveRootSubalgebra C.h C.positiveElement) at hp
    have hmap := envelopingMap_mem_positiveSpan f hn hp
    have hz : Umap f z'.val = z.val := by
      change Umap f (Umap f.symm z.val) = z.val
      rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
      exact (Umap f).apply_symm_apply z.val
    have hh : Umap f (inc C.h.incl (C.oppositeProjection z')) = inc C'.h.incl (q z) :=
      DFunLike.congr_fun hinc (C.oppositeProjection z')
    simpa only [map_sub, hz, hh] using hmap
  obtain ⟨r, _, huniq⟩ := existsUnique_opposite_harishChandra_projection_positive
    C'.h C'.positiveElement C'.regular
  have hp' := (existsUnique_opposite_harishChandra_projection_positive
    C'.h C'.positiveElement C'.regular).exists.choose_spec
  have hproj : C'.oppositeProjection = q := (huniq _ hp').trans (huniq q hq).symm
  have hproj' : C'.oppositeProjection.comp (envelopingCenterMapOfLieEquiv f) =
      B.comp C.oppositeProjection := by
    apply AlgHom.ext
    intro z
    let u := envelopingCenterMapOfLieEquiv f z
    have hu : envelopingCenterMapOfLieEquiv f.symm u = z := by
      apply Subtype.ext
      change Umap f.symm (Umap f z.val) = z.val
      rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
      exact (Umap f).symm_apply_apply z.val
    change C'.oppositeProjection u = B (C.oppositeProjection z)
    exact (DFunLike.congr_fun hproj u).trans (congrArg (fun t ↦ B (C.oppositeProjection t)) hu)
  have hw : (cartanEnvelopingEvaluation (lam' + C'.rho)).comp B =
      cartanEnvelopingEvaluation (lam + C.rho) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change cartanEnvelopingEvaluation (lam' + C'.rho) (Umap e (ι X)) =
      cartanEnvelopingEvaluation (lam + C.rho) (ι X)
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι, cartanEnvelopingEvaluation_ι,
      cartanEnvelopingEvaluation_ι]
    exact hweight X
  change ((cartanEnvelopingEvaluation (lam' + C'.rho)).comp C'.oppositeProjection).comp _ =
    (cartanEnvelopingEvaluation (lam + C.rho)).comp C.oppositeProjection
  rw [AlgHom.comp_assoc, hproj', ← AlgHom.comp_assoc, hw]

/-- A Cartan-preserving automorphism that fixes the enveloping centre
identifies the characters in the two chambers when it carries the
shifted weight and positive root spaces to the specified ones. -/
theorem centralCharacter_eq_of_conjugate_shiftedWeight
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H H' : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (hreg' : ∀ α : h.root, (α.1 H').re ≠ 0)
    (f : g ≃ₗ⁅ℂ⁆ g) (e : h ≃ₗ⁅ℂ⁆ h)
    (he : ∀ X : h, f X.val = (e X).val)
    (hn : ∀ X : positiveRootSubalgebra h H, f X.val ∈ positiveRootSubalgebra h H')
    (hz : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      envelopingCenterMapOfLieEquiv f z = z)
    (lam lam' : Module.Dual ℂ h)
    (hweight : ∀ X : h,
      (lam' + (PositiveCartan.mk h H' hreg').rho) (e X) =
        (lam + (PositiveCartan.mk h H hreg).rho) X) :
    (PositiveCartan.mk h H hreg).centralCharacter lam =
      (PositiveCartan.mk h H' hreg').centralCharacter lam' := by
  let C : PositiveCartan g := ⟨h, H, hreg⟩
  let C' : PositiveCartan g := ⟨h, H', hreg'⟩
  change C.centralCharacter lam = C'.centralCharacter lam'
  rw [← centralCharacter_comp_centerMap_of_shiftedWeight C C' f e he hn lam lam' hweight]
  ext z
  exact congrArg (C'.centralCharacter lam') (hz z)

/-- Harish–Chandra evaluation in a fixed Cartan only depends on the
chosen chamber of its regular element. -/
theorem centralCharacter_eq_of_root_signs
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H H' : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (hreg' : ∀ α : h.root, (α.1 H').re ≠ 0)
    (hs : ∀ α : h.root, 0 < (α.1 H).re ↔ 0 < (α.1 H').re)
    (lam : Module.Dual ℂ h) :
    (PositiveCartan.mk h H hreg).centralCharacter lam =
      (PositiveCartan.mk h H' hreg').centralCharacter lam := by
  classical
  let C : PositiveCartan g := ⟨h, H, hreg⟩
  let C' : PositiveCartan g := ⟨h, H', hreg'⟩
  have hn := (positiveRootSubalgebra_eq_iff_root_signs h H H').mpr hs
  have hρ : C.rho = C'.rho := by
    have hf : (Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H).re)) =
        Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H').re) := by
      ext α
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hs α
    change (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H).re),
        C.rootSystem.root α =
      (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 H').re),
        C.rootSystem.root α
    exact congrArg (fun s : Finset h.root ↦ (1 / 2 : ℂ) • ∑ α ∈ s, C.rootSystem.root α) hf
  have hp := (existsUnique_opposite_harishChandra_projection_positive h H hreg).exists.choose_spec
  have hp' := (existsUnique_opposite_harishChandra_projection_positive h H' hreg').exists.choose_spec
  have hproj : C.oppositeProjection = C'.oppositeProjection := by
    apply (existsUnique_opposite_harishChandra_projection_positive h H' hreg').unique
      (y₁ := C.oppositeProjection) (y₂ := C'.oppositeProjection)
    · intro z
      change z.val - inc h.incl (C.oppositeProjection z) ∈
        positiveLeftSpan (positiveRootSubalgebra h H')
      rw [← hn]
      exact hp z
    · exact hp'
  change (cartanEnvelopingEvaluation (lam + C.rho)).comp C.oppositeProjection =
    (cartanEnvelopingEvaluation (lam + C'.rho)).comp C'.oppositeProjection
  rw [hρ, hproj]

end ClassicalFPP.PositiveCartan
