import SharedGK.Modules.Basic
import ClassicalFPP.SmoothPartIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness

/-! Dependence of smooth compact coinduction on the finite inducing vectors. -/

noncomputable section

open Representation Langlands.RealCoveringGroups Function
open scoped Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

private local instance {W : Type*} [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W

private local instance {W : Type*} [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

variable {C K E H V W : Type*} [Group C] [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : C →* K) {ρ : Representation ℂ C V} {τ : Representation ℂ C W}

/-- Smooth local finiteness can be tested after an injective intertwiner. -/
theorem smoothPart_iff_of_injective
    {I : ModelWithCorners ℝ E H}
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (f : ρ.IntertwiningMap τ) (hf : Function.Injective f) (v : V) :
    f v ∈ smoothLocallyFinitePart I τ ↔ v ∈ smoothLocallyFinitePart I ρ := by
  refine ⟨?_, map_mem_smoothLocallyFinitePart f⟩
  rintro ⟨S, hv, hS, hs⟩
  let T : Subrepresentation ρ :=
    ⟨S.toSubmodule.comap f.toLinearMap, fun k v hv ↦ by
      change f (ρ k v) ∈ S
      rw [f.isIntertwining ρ τ]
      exact S.apply_mem_toSubmodule k hv⟩
  let j : T.toSubmodule →ₗ[ℂ] S.toSubmodule :=
    (f.toLinearMap.comp T.toSubmodule.subtype).codRestrict _ fun w ↦ w.property
  have hj : Function.Injective j := fun v w h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  let := hS
  let hT : Module.Finite ℂ T.toSubmodule := Module.Finite.of_injective j hj
  refine ⟨T, hv, hT, isSmoothFiniteRepresentation_of_injective_intertwining
    hS hT S.toRepresentation T.toRepresentation hs j hj ?_⟩
  intro k w
  exact Subtype.ext (f.isIntertwining ρ τ k w.val)

/-- Each value of a compact-finite equivariant function is a finite vector
for the inducing compact group. -/
theorem coinduced_value_mem_kFiniteVectors
    (f : coindV i τ) (hf : f ∈ kFiniteVectors (coind i τ)) (u : K) :
    f.val u ∈ kFiniteVectors τ := by
  obtain ⟨S, hS, hfin⟩ := hf
  let T : Subrepresentation ((coind i τ).comp i) :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule c _ h := S.apply_mem_toSubmodule (i c) h }
  have hu : coind i τ u f ∈ kFiniteVectors ((coind i τ).comp i) :=
    ⟨T, S.apply_mem_toSubmodule u hS, hfin⟩
  let e := coinducedIntertwiningEquiv i (coind i τ) τ (IntertwiningMap.id _)
  have h := map_mem_kFiniteVectors e hu
  change f.val (1 * u) ∈ kFiniteVectors τ at h
  simpa only [one_mul] using h

/-- An injective map whose image contains the finite inducing vectors
induces an isomorphism on the smooth compact-finite part. The map is
pointwise application of the inducing map. -/
theorem exists_smoothCompactCoinduction_equiv_of_contains_finite
    (a : ρ.IntertwiningMap τ) (ha : Injective a)
    (hfin : ∀ w ∈ kFiniteVectors τ, ∃ v, a v = w) :
    let S := smoothLocallyFinitePart IK (coind i ρ)
    let T := smoothLocallyFinitePart IK (coind i τ)
    ∃ e : Representation.Equiv S.toRepresentation T.toRepresentation,
      ∀ f u, (e f).val.val u = a (f.val.val u) := by
  classical
  intro S T
  let R := coindMap i a
  have hR : Injective R := by
    intro f g h
    exact Subtype.ext (funext fun u ↦ ha (congrArg (fun q : coindV i τ ↦ q.val u) h))
  let F := ClassicalFPP.smoothPartIntertwiner IK R
  have hF : Bijective F := by
    constructor
    · intro f g h
      exact Subtype.ext (hR (congrArg Subtype.val h))
    · intro f
      obtain ⟨U, hfU, hU, _⟩ := f.property
      have hf : f.val ∈ kFiniteVectors (coind i τ) := ⟨U, hfU, hU⟩
      choose g hg using fun u ↦ hfin _ (coinduced_value_mem_kFiniteVectors i f.val hf u)
      let w : coindV i ρ := ⟨g, fun c u ↦ ha (by
        calc
          a (g (i c * u)) = f.val.val (i c * u) := hg (i c * u)
          _ = τ c (f.val.val u) := f.val.property c u
          _ = τ c (a (g u)) := congrArg (τ c) (hg u).symm
          _ = _ := (a.isIntertwining ρ τ c (g u)).symm)⟩
      have hw : R w = f.val := Subtype.ext (funext hg)
      have hw' := (smoothPart_iff_of_injective (I := IK) R hR w).mp
        (hw.symm ▸ f.property)
      exact ⟨⟨w, hw'⟩, Subtype.ext hw⟩
  exact ⟨F.ofBijective hF, fun _ _ ↦ rfl⟩

end ClassicalFPP
