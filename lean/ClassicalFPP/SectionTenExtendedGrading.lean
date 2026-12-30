import ClassicalFPP.SectionTenCartanFactors
import ClassicalFPP.SectionTenSimpleRoots
import ClassicalFPP.SectionTenGradingParabolic

/-! Extending the given parabolic by the whole second factor. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


namespace RealFactors
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℂ I]
  (F : RealFactors R P S) (Q : ProperThetaStableParabolic P I)
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "T" => cartan F.e Q.C D
local notation "C₀" => positive F.e Q.C D
local notation "z₀" => grading F.e Q.C D Q.grading 0


theorem parabolic_mem (x : N) :
    x ∈ nonnegativeRootSubalgebra (T) (z₀) ↔ (F.e x).1 ∈ Q.q := by
  have hq : Q.q.toSubmodule = graded Q.C.h Q.grading (0 ≤ ·) := by
    rw [← graded_parabolic,nonnegativeRootSubalgebra_root_space,Q.parabolic_space]
  change x ∈ (nonnegativeRootSubalgebra (T) (z₀)).toSubmodule ↔ _ ∈ Q.q.toSubmodule
  rw [graded_parabolic,graded_iff,hq,graded_zero_top _ _ le_rfl]
  simp

theorem levi_mem (x : N) :
    x ∈ zeroRealRootSubalgebra (T) (z₀) ↔ (F.e x).1 ∈ Q.l := by
  have hl : Q.l.toSubmodule = graded Q.C.h Q.grading (· = 0) := by
    rw [← graded_levi,zeroRealRootSubalgebra_root_space,Q.levi_space]
  change x ∈ (zeroRealRootSubalgebra (T) (z₀)).toSubmodule ↔ _ ∈ Q.l.toSubmodule
  rw [graded_levi,graded_iff,hl,graded_zero_top D.h (· = 0) rfl]
  simp

theorem radical_mem (x : N) :
    x ∈ positiveRootSubalgebra (T) (z₀) ↔ (F.e x).1 ∈ Q.u ∧ (F.e x).2 = 0 := by
  change x ∈ (positiveRootSubalgebra (T) (z₀)).toSubmodule ↔
    (F.e x).1 ∈ (positiveRootSubalgebra Q.C.h Q.grading).toSubmodule ∧ _
  rw [graded_radical,graded_radical,graded_iff,graded_zero_bot _ _ (lt_irrefl _),Submodule.mem_bot]

theorem parabolic_proper : nonnegativeRootSubalgebra (T) (z₀) ≠ ⊤ := by
  intro h
  apply Q.proper
  apply top_unique
  intro x _
  have hx : F.e.symm (x,0) ∈ nonnegativeRootSubalgebra (T) (z₀) := by rw [h]; trivial
  simpa only [LieEquiv.apply_symm_apply] using (F.parabolic_mem Q D _).mp hx

theorem stable (x : N) : R.theta.toLinearMap.baseChange ℂ x ∈ nonnegativeRootSubalgebra (T) (z₀) ↔
    x ∈ nonnegativeRootSubalgebra (T) (z₀) := by
  rw [parabolic_mem,parabolic_mem,F.theta]
  exact Q.theta_stable _

theorem imaginary : ∃ x : R.kReal, (z₀).val = Complex.I ⊗ₜ[ℝ] x.val := by
  obtain ⟨y,hy⟩ := Q.imaginary_compact
  obtain ⟨x,hx⟩ := F.imag y 0
  refine ⟨x,F.e.injective ?_⟩
  refine (grading_val F.e Q.C D Q.grading 0).trans (Eq.trans ?_ hx.symm)
  rw [hy]
  simp

theorem on_left (α : Q.C.h.root) : (left F.e Q.C D α).val (z₀) = α.val Q.grading := by
  change join F.e Q.C D (α.val.toLinear,0) (z₀) = _
  rw [evaluate,LinearMap.zero_apply,add_zero]
  rfl

theorem on_right (α : D.h.root) : (right F.e Q.C D α).val (z₀) = 0 := by
  change join F.e Q.C D (0,α.val.toLinear) (z₀) = _
  rw [evaluate,LinearMap.zero_apply,map_zero,zero_add]

theorem real_grade (α : (T).root) : (α.val (z₀)).im = 0 := by
  rcases alternatives F.e Q.C D α with ⟨β,rfl⟩|⟨β,rfl⟩
  · rw [on_left]; exact Q.grading_real β
  rw [on_right,Complex.zero_im]

theorem adapted (α : (T).root) (hα : (C₀).rootBase.IsPos α) : 0 ≤ (α.val (z₀)).re := by
  rcases alternatives F.e Q.C D α with ⟨β,rfl⟩|⟨β,rfl⟩
  · rw [on_left]; exact Q.adapted _ ((left_pos F.e Q.C D β).mp hα)
  rw [on_right,Complex.zero_re]

/-- The parabolic whose Levi is the product of the original Levi and
the entire second factor. -/
def extend {J : Type} [CommRing J] [HopfAlgebra ℂ J]
    (f : (ℂ ⊗[ℝ] U) →ₐc[ℂ] J) (hs : Function.Surjective f)
    (hf : RingHom.ker f.toAlgHom.toRingHom = rationalStabilizerIdeal R.adjoint.coact (z₀).val) :
    ProperThetaStableParabolic R J :=
  ofStabilizer R (C₀) (z₀) (F.imaginary Q D) (F.real_grade Q D) (F.adapted Q D)
    (F.parabolic_proper Q D) (F.stable Q D) f hs hf

end RealFactors
end ClassicalFPP.SectionTen
