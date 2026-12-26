import ClassicalFPP.SectionSixSignatureCoordinates
import ClassicalFPP.SectionSixSites

/-! Vanishing of the rational residual shift for the original orthogonal
site cutoff, in the standard real signature presentation. -/

noncomputable section
open LieAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- The compact grading is one on the discarded prefix and zero on the retained tail. -/
def compactCutoffGrading (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val < n - k then 1 else 0

/-- A compact Cartan direction supported on the last `k` coordinates. -/
def IsTailCartanDirection {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i, i.val < n - k → x i = 0

theorem compactCutoffGrading_ne_zero_iff {n k : ℕ} (i : Fin n) :
    compactCutoffGrading n k i ≠ 0 ↔ i.val < n - k := by
  unfold compactCutoffGrading
  split_ifs with hi <;> simp [hi]

theorem compactCutoffGrading_tail {n k : ℕ} (i : Fin n) (hi : n - k ≤ i.val) :
    compactCutoffGrading n k i = 0 := by
  exact if_neg (not_lt.mpr hi)

def originalOrthogonalCutoffRotation {p q ε δ : ℕ} (α : Weight p) (β : Weight q) :
    SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q) :=
  signatureRotation (Fin ε) (Fin p) (Fin δ) (Fin q)
    (compactCutoffGrading p (zeroLength α))
    (compactCutoffGrading q (retainedRank β (zeroLength α) ε δ))

theorem zero_grading_noncompact_nilradical {J : Type*} [Fintype J] [DecidableEq J]
    (opp : J → J) (c : J → Bool) :
    positiveNoncompactMatrices opp (fun _ ↦ 0) c = ⊥ := by
  apply le_antisymm
  · intro M hM
    change M = 0
    ext i j
    exact hM.2.1 i j (lt_irrefl 0)
  · exact bot_le

variable {p q ε δ : ℕ} {A₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q))]
  {P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q))}
  (Q : ProperThetaStableParabolic P B) {D₀ : CompactWeightData P} (C : BottomLayerCartan D₀ Q)

theorem compact_cutoff_shift_zero (u s : ℕ)
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin p) (Fin δ) (Fin q))
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q)) =
      Complex.I ⊗ₜ[ℝ] signatureRotation (Fin ε) (Fin p) (Fin δ) (Fin q)
        (compactCutoffGrading p u) (compactCutoffGrading q s))
    (T : D₀.h) (x : Fin p → ℝ) (y : Fin q → ℝ)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q)) =
      Complex.I ⊗ₜ[ℝ] signatureRotation (Fin ε) (Fin p) (Fin δ) (Fin q) x y)
    (hx : IsTailCartanDirection u x) (hy : IsTailCartanDirection s y) :
    C.noncompactShift T = 0 := by
  exact signature_bottomLayer_shift_zero (Fin ε) (Fin p) (Fin δ) (Fin q) Q C hθ
    (compactCutoffGrading p u) x (compactCutoffGrading q s) y hgrading T hT
    (fun i hi ↦ hx i ((compactCutoffGrading_ne_zero_iff i).mp hi))
    (fun i hi ↦ hy i ((compactCutoffGrading_ne_zero_iff i).mp hi))

/-- The retained ranks are those computed from the original compact rows.
The zero determinant shift follows for every residual Cartan direction. -/
theorem original_cutoff_shift_zero (α : Weight p) (β : Weight q)
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin p) (Fin δ) (Fin q))
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q)) =
      Complex.I ⊗ₜ[ℝ] originalOrthogonalCutoffRotation (ε := ε) (δ := δ) α β)
    (T : D₀.h) (x : Fin p → ℝ) (y : Fin q → ℝ)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q)) =
      Complex.I ⊗ₜ[ℝ] signatureRotation (Fin ε) (Fin p) (Fin δ) (Fin q) x y)
    (hx : IsTailCartanDirection (zeroLength α) x)
    (hy : IsTailCartanDirection (retainedRank β (zeroLength α) ε δ) y) :
    C.noncompactShift T = 0 := by
  exact compact_cutoff_shift_zero Q C (zeroLength α) (retainedRank β (zeroLength α) ε δ)
    hθ hgrading T x y hT hx hy

/-- The complex span of the retained compact rotation directions. -/
def originalResidualCartanSpan (α : Weight p) (β : Weight q) : Submodule ℂ D₀.h :=
  Submodule.span ℂ {T | ∃ (x : Fin p → ℝ) (y : Fin q → ℝ),
    ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q)) =
      Complex.I ⊗ₜ[ℝ] signatureRotation (Fin ε) (Fin p) (Fin δ) (Fin q) x y ∧
    IsTailCartanDirection (zeroLength α) x ∧
    IsTailCartanDirection (retainedRank β (zeroLength α) ε δ) y}

theorem original_cutoff_shift_zero_on_span (α : Weight p) (β : Weight q)
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin p) (Fin δ) (Fin q))
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin p) (Fin δ) (Fin q)) =
      Complex.I ⊗ₜ[ℝ] originalOrthogonalCutoffRotation (ε := ε) (δ := δ) α β)
    {T : D₀.h} (hT : T ∈ originalResidualCartanSpan (D₀ := D₀) α β) :
    C.noncompactShift T = 0 := by
  have hK : originalResidualCartanSpan (D₀ := D₀) α β ≤ LinearMap.ker C.noncompactShift := by
    apply Submodule.span_le.mpr
    rintro U ⟨x, y, hU, hx, hy⟩
    exact LinearMap.mem_ker.mpr (original_cutoff_shift_zero Q C α β hθ hgrading U x y hU hx hy)
  exact LinearMap.mem_ker.mp (hK hT)

end ClassicalFPP.SectionSix
