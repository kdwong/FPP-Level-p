import AlgebraicFPP.SphericalStabilizer
import ClassicalFPP.CartanSplitSpectrum
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.SplitAdjointCompactIntersection

/-! The adjoint spectrum and the compact intersection for a real split grading. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule SectionSix ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A
local notation "θ" => complexificationLieEquiv P.theta

variable (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)

include hr hp

theorem real_split : ∃ S : g, (1:ℂ) ⊗ₜ[ℝ] S = H ∧ P.theta S = -S := by
  obtain ⟨S,rfl⟩ := exists_real_lie_element H hr
  refine ⟨S,rfl,?_⟩
  rw [complexificationLieEquiv_tmul,← TensorProduct.tmul_neg] at hp
  let f : (G) →ₗ[ℝ] g := (TensorProduct.lid ℝ g).toLinearMap.comp (Complex.reLm.rTensor g)
  have he (X : g) : f ((1:ℂ) ⊗ₜ[ℝ] X) = X := by
    change TensorProduct.lid ℝ g ((TensorProduct.map Complex.reLm LinearMap.id)
      ((1:ℂ) ⊗ₜ[ℝ] X)) = X
    rw [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul]
    exact one_smul ℝ X
  exact (he (P.theta S)).symm.trans ((congrArg f hp).trans (he (-S)))

theorem real_span :
    (⨆ t : ℝ, (ad ℂ (G) H).eigenspace (t:ℂ)) = ⊤ := by
  obtain ⟨S,rfl,hS⟩ := real_split P H hr hp
  exact P.split_adjoint_real_eigenspaces_eq_top S hS

theorem eigenvalues_real (z : ℂ) (X : G) (hx : X ≠ 0) (he : ⁅H,X⁆ = z • X) : z.im = 0 := by
  obtain ⟨S,rfl,hS⟩ := real_split P H hr hp
  exact P.split_adjoint_eigenvalue_real S hS z X hx he

theorem eigenspaces_span :
    (⨆ z : ℂ, (ad ℂ (G) H).eigenspace z) = ⊤ := by
  apply top_unique
  rw [← real_span P H hr hp]
  exact iSup_le fun t ↦ le_iSup (fun z : ℂ ↦ (ad ℂ (G) H).eigenspace z) (t:ℂ)

theorem compact_sum :
    (nonnegativeAdjointSubalgebra H).toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
  have hk : P.k.toSubmodule = Module.End.eigenspace (θ).toLinearMap 1 := by
    ext v
    rw [Module.End.mem_eigenspace_iff,one_smul]
    exact cartan_compact_iff_complexTheta_fixed P v
  rw [hk]
  exact nonnegativeAdjoint_sup_fixed_eq_top (θ) parabolic_complexTheta_involutive
    H hp (real_span P H hr hp)

omit hr in
theorem compact_mem_iff {X : G} (hx : X ∈ P.k) :
    X ∈ nonnegativeAdjointSubalgebra H ↔ ⁅H,X⁆ = 0 :=
  nonnegativeAdjoint_fixed_iff_commutes (θ) H hp X
    ((cartan_compact_iff_complexTheta_fixed P X).mp hx)

end ClassicalFPP.OrdinaryGrading
