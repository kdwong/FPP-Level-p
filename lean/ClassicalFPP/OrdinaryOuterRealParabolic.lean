import ClassicalFPP.OrdinaryOuterCompactTangent
import ClassicalFPP.SemisimpleAdjointRootGrading
import ClassicalFPP.SplitAdjointParabolic

/-! The real parabolic underlying the chosen ordinary induction. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "p" => J.data.outer.parabolicData.parabolic

/-- The real Lie algebra consisting of the real vectors in the chosen
ordinary parabolic. -/
def outerRealParabolic : LieSubalgebra ℝ g₀ where
  carrier := {X | (1 : ℂ) ⊗ₜ[ℝ] X ∈ p}
  zero_mem' := by
    change (1 : ℂ) ⊗ₜ[ℝ] (0 : g₀) ∈ p
    rw [TensorProduct.tmul_zero]
    exact (p).zero_mem
  add_mem' {X Y} hX hY := by
    change (1 : ℂ) ⊗ₜ[ℝ] (X + Y) ∈ p
    rw [TensorProduct.tmul_add]
    exact (p).add_mem hX hY
  smul_mem' r X hX := by
    change (1 : ℂ) ⊗ₜ[ℝ] (r • X) ∈ p
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ r ((1 : ℂ) ⊗ₜ[ℝ] X)]
    exact (p).smul_mem _ (show (1 : ℂ) ⊗ₜ[ℝ] X ∈ p from hX)
  lie_mem' {X Y} hX hY := by
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅X, Y⁆ ∈ p
    simpa only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] using (p).lie_mem hX hY

/-- The actual ordinary parabolic is the sum of the real nonnegative
adjoint eigenspaces of its grading. -/
theorem outerParabolic_eq_nonnegativeAdjoint :
    p = nonnegativeAdjointSubalgebra J.ordinaryGrading.val := by
  obtain ⟨Y, hY⟩ := J.ordinaryGrading_real
  let H := J.ordinaryGrading
  have hθ : complexificationLieEquiv P.theta H.val = -H.val := by
    rw [← G.theta_include, J.ordinaryGrading_noncompact]
    rfl
  have hYθ : P.theta Y = -Y := by
    have h : (1 : ℂ) ⊗ₜ[ℝ] P.theta Y = (1 : ℂ) ⊗ₜ[ℝ] (-Y) := by
      simpa only [H, hY, complexificationLieEquiv_tmul, TensorProduct.tmul_neg] using hθ
    simpa only [complexificationPart_tmul, show Complex.reLm 1 = 1 from rfl, one_smul] using
      congrArg (complexificationPart Complex.reLm) h
  have htop : (⨆ r : ℂ, (LieAlgebra.ad ℂ g H.val).eigenspace r) = ⊤ := by
    apply top_unique
    have ht := P.split_adjoint_real_eigenspaces_eq_top Y hYθ
    rw [← ht]
    exact iSup_le fun r ↦ le_iSup_of_le (r : ℂ) (by rw [show H.val = (1 : ℂ) ⊗ₜ[ℝ] Y from hY])
  have hreal (r : ℂ) (v : g) (hv : v ≠ 0) (he : ⁅H.val, v⁆ = r • v) : r.im = 0 :=
    P.split_adjoint_eigenvalue_real Y hYθ r v hv
      (by simpa only [H, hY] using he)
  let _ := G.isCartan
  apply LieSubalgebra.toSubmodule_injective
  change (p).toSubmodule =
    ⨆ r : {r : ℝ // 0 ≤ r}, (LieAlgebra.ad ℂ g H.val).eigenspace (r.val : ℂ)
  rw [iSup_subtype, J.outer_parabolic]
  simpa only [H, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule] using
    (semisimpleAdjoint_real_grading_eq G.cartan H htop hreal (fun r ↦ 0 ≤ r)).symm

/-- The chosen ordinary parabolic is the complexification of its actual
real form. The proof uses the real spectrum of the adjoint of the
noncompact grading element, including its zero eigenspace. -/
theorem outerRealParabolic_complexification :
    complexifiedLieSubalgebra J.outerRealParabolic = p := by
  obtain ⟨Y, hY⟩ := J.ordinaryGrading_real
  let H := J.ordinaryGrading
  have hpar : (p).toSubmodule =
      ⨆ r : ℝ, ⨆ (_ : 0 ≤ r), (LieAlgebra.ad ℂ g H.val).eigenspace (r : ℂ) := by
    rw [J.outerParabolic_eq_nonnegativeAdjoint]
    exact iSup_subtype
  have hpart (q : ℂ →ₗ[ℝ] ℝ) {v : g} (hv : v ∈ p) :
      complexificationPart q v ∈ J.outerRealParabolic := by
    rw [show v ∈ p ↔ v ∈ (p).toSubmodule from Iff.rfl, hpar] at hv
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => exact map_add (complexificationPart q) v w ▸ add_mem hv hw
    | mem r w hw =>
      induction hw using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw => exact map_add (complexificationPart q) v w ▸ add_mem hv hw
      | mem hr w hw =>
        have hbr : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, w⁆ = (r : ℂ) • w := by
          have h := Module.End.mem_eigenspace_iff.mp hw
          change ⁅H.val, w⁆ = (r : ℂ) • w at h
          simpa only [H, hY] using h
        have hbr' : ⁅w, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = (-r : ℝ) • w := by
          rw [← lie_skew, hbr, neg_smul]
          exact congrArg Neg.neg (IsScalarTower.algebraMap_smul ℂ r w)
        have hq := congrArg (complexificationPart q) hbr'
        rw [complexificationPart_lie_one_tmul, map_smul, neg_smul] at hq
        have hq' : ⁅Y, complexificationPart q w⁆ = r • complexificationPart q w := by
          rw [← lie_skew, hq, neg_neg]
        change (1 : ℂ) ⊗ₜ[ℝ] complexificationPart q w ∈ (p).toSubmodule
        rw [hpar]
        apply Submodule.mem_iSup_of_mem r
        apply Submodule.mem_iSup_of_mem hr
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅H.val, (1 : ℂ) ⊗ₜ[ℝ] complexificationPart q w⁆ =
          (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] complexificationPart q w)
        rw [show H.val = (1 : ℂ) ⊗ₜ[ℝ] Y from hY,
          LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hq', TensorProduct.tmul_smul]
        simp [TensorProduct.smul_tmul']
  ext v
  rw [mem_complexifiedLieSubalgebra_iff]
  refine ⟨fun ⟨hr, hi⟩ ↦ ?_, fun hv ↦ ⟨hpart _ hv, hpart _ hv⟩⟩
  change (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm v ∈ p at hr
  change (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.imLm v ∈ p at hi
  have hi' : Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm v ∈ p := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using (p).smul_mem Complex.I hi
  rw [complexification_eq_parts v]
  exact (p).add_mem hr hi'

/-- The compact and ordinary parabolic tangent spaces already span over
the real form whenever their complexifications span. -/
theorem outerRealParabolic_tangent_sum
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤) :
    Function.Surjective (J.outerRealParabolic.incl.toLinearMap.coprod P.kReal.incl.toLinearMap) := by
  intro X
  have hx : (1 : ℂ) ⊗ₜ[ℝ] X ∈ (p).toSubmodule ⊔ P.k.toSubmodule := by rw [hspan]; trivial
  obtain ⟨Y, hY, Z, hZ, he⟩ := Submodule.mem_sup.mp hx
  have hY' : Y ∈ complexifiedLieSubalgebra J.outerRealParabolic :=
    J.outerRealParabolic_complexification.symm ▸ hY
  have hZ' : Z ∈ complexifiedLieSubalgebra P.kReal := hZ
  let r : g →ₗ[ℝ] g₀ := complexificationPart Complex.reLm
  refine ⟨(⟨r Y, ((mem_complexifiedLieSubalgebra_iff _ _).mp hY').1⟩,
    ⟨r Z, ((mem_complexifiedLieSubalgebra_iff _ _).mp hZ').1⟩), ?_⟩
  change r Y + r Z = X
  simpa only [r, map_add, complexificationPart_tmul, show Complex.reLm 1 = 1 from rfl, one_smul]
    using congrArg r he

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
