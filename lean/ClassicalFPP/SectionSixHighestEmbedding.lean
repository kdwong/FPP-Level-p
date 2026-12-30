import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight

/-! Comparison with a compact representation having a specified highest line.
The irreducible source is a Lie module; a compact-group action on the source
is not assumed. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped ContDiff Manifold MonoidAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [IsTopologicalGroup K] [T2Space K] [ConnectedSpace K] [CompactSpace K]
  [Fintype J] [DecidableEq J] {opp : J → J}
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]

local notation "𝔤[" σ "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix σ)

variable [LieRingModule 𝔤[opp] V] [LieModule ℂ 𝔤[opp] V]
  [LieModule.IsIrreducible ℂ 𝔤[opp] V]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

/-- An irreducible orthogonal Lie module embeds in a compact representation
when the specified highest-weight line is unique in that representation. -/
theorem exists_orthogonalLie_embedding_into_compact_highest_line
    (ho : Function.Involutive opp) (h : J → ℝ)
    (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (hU : Module.Finite ℂ U) (σ : Representation ℂ K U)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σ)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ 𝔤[opp])
    (v : V) (u : U) (hv : v ≠ 0) (hu : u ≠ 0)
    (χ : ∀ (a : J → ℂ), (∀ i, a (opp i) = -a i) → ℂ) :
    let F := (complexifiedFiniteRepresentationLieHom hU σ hσ).comp e.symm.toLieHom
    (∀ a ha, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = χ a ha • v) →
    (∀ a ha, F (orthogonalPairingDiagonal opp ho a ha) u = χ a ha • u) →
    (∀ w, (∀ a ha, F (orthogonalPairingDiagonal opp ho a ha) w = χ a ha • w) →
      w ∈ ℂ ∙ u) →
    (∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0 ∧
      F (orthogonalPairingRootVector opp ho i j) u = 0) →
    ∃ f : V →ₗ[ℂ] U, Function.Injective f ∧ f v = u ∧
      ∀ X w, f ⁅X, w⁆ = F X (f w) := by
  intro F hvD huF hline hpos
  letI := hU
  let x := σ.asModuleEquiv.symm u
  let S := ℂ[K] ∙ x
  let Jd := {a : J → ℂ // ∀ i, a (opp i) = -a i}
  let X (a : Jd) := e.symm (orthogonalPairingDiagonal opp ho a.val a.property)
  letI : IsSimpleModule ℂ[K] S :=
    isSimpleModule_span_of_complexified_weight_line hU σ hσ X
      (fun a ↦ χ a.val a.property) u hu
      (fun a ↦ huF a.val a.property) (fun w hw ↦ hline w
        (fun a ha ↦ hw (⟨a, ha⟩ : Jd)))
  have hxS : x ∈ S := Submodule.mem_span_singleton_self x
  let τ := Representation.ofModule' (k := ℂ) (G := K) S
  letI : Representation.IsIrreducible τ := isIrreducible_ofModule'_of_isSimpleModule S
  let j : τ.IntertwiningMap σ :=
    ⟨σ.asModuleEquiv.toLinearMap.comp (S.subtype.restrictScalars ℂ), fun g ↦ by
      ext y
      change σ.asModuleEquiv (MonoidAlgebra.of ℂ K g • (y : σ.asModule)) =
        σ g (σ.asModuleEquiv (y : σ.asModule))
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]⟩
  have hj : Function.Injective j := σ.asModuleEquiv.injective.comp S.subtype_injective
  letI : Module ℝ S := Module.restrictScalars ℝ ℂ S
  letI : IsScalarTower ℝ ℂ S := IsScalarTower.restrictScalars ℝ ℂ S
  let hSfin : Module.Finite ℂ S := Module.Finite.of_injective j.toLinearMap hj
  let hτ := isSmoothFiniteRepresentation_of_injective_intertwining hU hSfin σ τ hσ
    j.toLinearMap hj (j.isIntertwining τ σ)
  let y : S := ⟨x, hxS⟩
  have hjy : j y = u := σ.asModuleEquiv.apply_symm_apply u
  have hy : y ≠ 0 := fun he ↦ hu (by rw [← hjy, he, map_zero])
  let A := (complexifiedFiniteRepresentationLieHom hSfin τ hτ).comp e.symm.toLieHom
  have hnat (X : 𝔤[opp]) (w : S) : j (A X w) = F X (j w) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hU hSfin σ τ hσ hτ
      j.toLinearMap (j.isIntertwining τ σ) (e.symm X) w
  letI : LieRingModule 𝔤[opp] S := LieRingModule.compLieHom S A
  letI : LieModule ℂ 𝔤[opp] S := LieModule.compLieHom S A
  letI : LieModule.IsIrreducible ℂ 𝔤[opp] S := isIrreducible_orthogonal_differential hSfin τ hτ e
  have hyD (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i) :
      A (orthogonalPairingDiagonal opp ho a ha) y = χ a ha • y := by
    apply hj
    rw [hnat, map_smul, hjy, huF]
  let evV : 𝔤[opp] →ₗ[ℂ] V :=
    { toFun X := ⁅X, v⁆
      map_add' X Y := add_lie X Y v
      map_smul' c X := smul_lie c X v }
  let evU := (LinearMap.applyₗ (R := ℂ) (M := U) u).comp F.toLinearMap
  obtain ⟨f, hf⟩ := exists_orthogonalLieModuleEquiv_of_same_highestWeight ho h hh hinj v y hv hy
    (fun a ha ↦ ⟨χ a ha, hvD a ha, hyD a ha⟩) (by
      intro H α hα X hX
      have h₁ : ⁅X, v⁆ = 0 := LinearMap.mem_ker.mp
        (orthogonalPairing_positive_eigenspace_le_ker opp ho h hh evV
          (fun i j hij ↦ (hpos i j hij).1) α hα hX)
      have h₂ : F X u = 0 := LinearMap.mem_ker.mp
        (orthogonalPairing_positive_eigenspace_le_ker opp ho h hh evU
          (fun i j hij ↦ (hpos i j hij).2) α hα hX)
      refine ⟨h₁, hj ?_⟩
      change j (A X y) = j 0
      rw [hnat, hjy, map_zero, h₂])
  refine ⟨j.toLinearMap.comp f.toLinearEquiv.toLinearMap, hj.comp f.injective,
    (congrArg j hf).trans hjy, ?_⟩
  intro X w
  change j (f ⁅X, w⁆) = F X (j (f w))
  have he : f ⁅X, w⁆ = A X (f w) := f.map_lie X w
  exact (congrArg j he).trans (hnat X (f w))

end ClassicalFPP.SectionSix
