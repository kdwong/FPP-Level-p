import ClassicalFPP.SectionFourPlaneOriginalReflection
import ClassicalFPP.SectionFourPlaneCircleIntegration
import ClassicalFPP.SmoothLocallyFiniteInvariant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-! Primitive generators from irreducibility and the lowest original circle weight. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance lowestCircleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance lowestCircleTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "SO₂" => ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]

/-- The positive integer `k` is the least absolute integral circle weight:
the weight `k` occurs, and every integral weight strictly between `-k` and `k` is absent.
The original circle differential is `Complex.I` times the action of `planeH`. -/
def HasLowestPlaneCircleWeight (k : ℕ) : Prop :=
  (∃ vp : D, vp ≠ 0 ∧ ⁅planeH, vp⁆ = (k : ℂ) • vp) ∧
    ∀ (a : ℤ), -(k : ℤ) < a → a < (k : ℤ) →
      ∀ d : D, ⁅planeH, d⁆ = (a : ℂ) • d → d = 0

variable (ρ : Representation ℂ O₂ D)
  (h : IsHarishChandraModule (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))

include h in
theorem planeOriginalLieSubmodule_circle_invariant (N : LieSubmodule ℂ planeLie D)
    (g : SO₂) (d : D) (hd : d ∈ N) :
    ρ (planeOriginalSpecialOrthogonalPlaneInclusion g) d ∈ N := by
  let i := planeOriginalSpecialOrthogonalPlaneInclusion
  let hi := planeOriginalSpecialOrthogonalPlaneInclusion_smooth
  have hZ (X : GroupLieAlgebra Iₒ O₂) (d : D) (hd : d ∈ N) :
      smoothLocallyFiniteDifferential h.isSmoothLocallyFinite X d ∈ N := by
    obtain ⟨a, rfl⟩ := planeOriginalCircleTangent_spans X
    rw [map_smul, LinearMap.smul_apply]
    apply N.smul_mem
    have he := planeOriginalInducing_cartan ρ h d
    have hz : smoothLocallyFiniteDifferential h.isSmoothLocallyFinite planeOriginalCircleTangent d =
        Complex.I • ⁅planeH, d⁆ := by
      rw [he, smul_smul]
      norm_num [Complex.I_sq]
    rw [hz]
    exact N.smul_mem _ (N.lie_mem hd)
  exact submodule_invariant_of_smoothLocallyFiniteDifferential
    (ρ.comp i) (h.isSmoothLocallyFinite.comp i hi) N.toSubmodule
    (fun X d hd ↦ by
      rw [smoothLocallyFiniteDifferential_comp_hom h.isSmoothLocallyFinite i hi]
      exact hZ _ d hd) g d hd

include h in
theorem planeOriginalReflectedPair_lieSpan_invariant (vp : D) :
    let N := LieSubmodule.lieSpan ℂ planeLie
      ({vp, ρ planeOriginalPlaneReflection vp} : Set D)
    ∀ (g : O₂) (d : D), d ∈ N → ρ g d ∈ N := by
  intro N
  have hR (d : D) (hd : d ∈ N) : ρ planeOriginalPlaneReflection d ∈ N := by
    induction hd using LieSubmodule.lieSpan_induction with
    | mem d hd =>
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact LieSubmodule.subset_lieSpan (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · obtain rfl := Set.mem_singleton_iff.mp hd
        rw [← Module.End.mul_apply, ← map_mul, planeOriginalPlaneReflection_square,
          map_one, Module.End.one_apply]
        exact LieSubmodule.subset_lieSpan (Set.mem_insert _ _)
    | zero => rw [map_zero]; exact N.zero_mem
    | add d e hd he ihd ihe => rw [map_add]; exact N.add_mem ihd ihe
    | smul c d hd ih => rw [map_smul]; exact N.smul_mem c ih
    | lie X d hd ih =>
      have hc := planeOriginalInducing_matrix_covariant ρ h planeOriginalPlaneReflection X.val d
      change ρ planeOriginalPlaneReflection ⁅planeTracelessProjection X.val, d⁆ = _ at hc
      rw [planeTracelessProjection_val] at hc
      rw [hc]
      exact N.lie_mem ih
  have hH (g : O₂) (hg : g ∈ (GeneralLinearGroup.det.comp (O₂).subtype).ker)
      (d : D) (hd : d ∈ N) : ρ g d ∈ N := by
    obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective (⟨g, hg⟩ :
      (GeneralLinearGroup.det.comp (O₂).subtype).ker)
    have he : planeOriginalSpecialOrthogonalPlaneInclusion s = g := congrArg Subtype.val hs
    rw [← he]
    exact planeOriginalLieSubmodule_circle_invariant ρ h N s d hd
  intro g d hd
  rcases typeAOrthogonal_mem_kernel_or_translate (1 : Fin 2) g with hg | hg
  · exact hH g hg d hd
  · let r := planeOriginalPlaneReflection
    let c := r⁻¹ * g
    have hc : c ∈ (GeneralLinearGroup.det.comp (O₂).subtype).ker := hg
    have he : g = r * c := by simp [c]
    rw [he, map_mul, Module.End.mul_apply]
    exact hR _ (hH c hc d hd)

include h in
/-- In an irreducible original Harish-Chandra module, a vector and its reflected
vector generate the whole derived plane module. -/
theorem planeOriginalReflectedPair_lieSpan_eq_top
    [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (vp : D) (hvp : vp ≠ 0) :
    LieSubmodule.lieSpan ℂ planeLie
      ({vp, ρ planeOriginalPlaneReflection vp} : Set D) = ⊤ := by
  let N := LieSubmodule.lieSpan ℂ planeLie
    ({vp, ρ planeOriginalPlaneReflection vp} : Set D)
  let σ := (planeUntwistedAction (D := D)).comp
    (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom
  obtain ⟨S, hS⟩ := (exists_jointActionSubmodule_iff ρ σ N.toSubmodule).mpr
    ⟨planeOriginalReflectedPair_lieSpan_invariant ρ h vp, fun _ _ hd ↦ N.lie_mem hd⟩
  rcases eq_bot_or_eq_top S with hz | ht
  · have hv : vp ∈ N := LieSubmodule.subset_lieSpan (Set.mem_insert _ _)
    change vp ∈ N.toSubmodule at hv
    rw [← hS, hz] at hv
    exact False.elim (hvp hv)
  · apply LieSubmodule.toSubmodule_injective
    change N.toSubmodule = ⊤
    rw [← hS, ht]
    rfl

include h in
/-- The lowest original circle weights yield the two primitive generators
required by the real-plane transition, without assuming those generators. -/
theorem exists_planeOriginalPrimitiveGenerators
    [IsSimpleModule (jointActionAlgebra ρ ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k) (hlow : HasLowestPlaneCircleWeight (D := D) k) :
    ∃ vp vm : D,
      plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)) ∧
      plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)) ∧
      LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤ := by
  obtain ⟨vp, hvp, hHp⟩ := hlow.1
  let vm := ρ planeOriginalPlaneReflection vp
  have hHf : ⁅planeH, ⁅planeF, vp⁆⁆ = ((k : ℂ) - 2) • ⁅planeF, vp⁆ := by
    rw [leibniz_lie, plane_sl2.lie_lie_smul_f ℂ, neg_lie, smul_lie, hHp, lie_smul]
    module
  have hFp : ⁅planeF, vp⁆ = 0 :=
    hlow.2 ((k : ℤ) - 2) (by omega) (by omega) _ (by simpa using hHf)
  have hvm : vm ≠ 0 := by
    intro hz
    apply hvp
    have he := congrArg (ρ planeOriginalPlaneReflection) hz
    simpa only [vm, ← Module.End.mul_apply, ← map_mul, planeOriginalPlaneReflection_square,
      map_one, Module.End.one_apply, map_zero] using he
  have hHm : ⁅planeH, vm⁆ = -(k : ℂ) • vm := by
    have he := planeOriginalInducing_reflection_cartan ρ h vp
    rw [hHp, map_smul] at he
    apply neg_injective
    simpa only [neg_smul, neg_neg] using he.symm
  have hHe : ⁅planeH, ⁅planeE, vm⁆⁆ = (-(k : ℂ) + 2) • ⁅planeE, vm⁆ := by
    rw [leibniz_lie, plane_sl2.lie_h_e_smul ℂ, smul_lie, hHm, lie_smul]
    module
  have hEm : ⁅planeE, vm⁆ = 0 :=
    hlow.2 (-(k : ℤ) + 2) (by omega) (by omega) _ (by simpa using hHe)
  refine ⟨vp, vm, ⟨hvp, ?_, hFp⟩, ⟨hvm, hHm, hEm⟩,
    planeOriginalReflectedPair_lieSpan_eq_top ρ h vp hvp⟩
  change ⁅-planeH, vp⁆ = -(k : ℂ) • vp
  rw [neg_lie, hHp, neg_smul]

end ClassicalFPP.SectionFour.RealPlane
