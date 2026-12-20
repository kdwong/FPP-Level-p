import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCartan
import ClassicalFPP.SectionFourTrivialParabolicComparison
import ClassicalFPP.OrdinaryParabolicAdjointTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactOrthogonalSplit

/-! The algebraic half-density on the real split parabolic. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (c : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "E" => (symplecticComplexification (I := Fin n))
local notation "p₀" => lemma47SplitParabolicMatrixLie (S := ℝ) c
local notation "p" => lemma47OriginalSplitParabolicLie n c
local notation "l₀" => lemma47SplitLeviMatrixLie (S := ℝ) c
local notation "l" => lemma47OriginalSplitLeviLie n c

private local instance : IsKilling ℝ g₀ := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

private theorem split_real_matrix_part (a : ℂ →ₗ[ℝ] ℝ) (x : g) (i j : Ax) :
    (complexificationPart a x).val i j = a ((E x).val i j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z y =>
    rw [complexificationPart_tmul, symplecticComplexification_tmul]
    change a z * y.val i j = a (z * (y.val i j : ℂ))
    rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add]
    change (complexificationPart a x).val i j + (complexificationPart a y).val i j =
      a ((E x).val i j + (E y).val i j)
    rw [map_add, hx, hy]

private theorem complexified_eq_of_entry_vanishing
    (Q : LieSubalgebra ℝ g₀) (P : LieSubalgebra ℂ g) (r : Ax → Ax → Prop)
    (hQ : ∀ y : g₀, y ∈ Q ↔ ∀ i j, r i j → y.val i j = 0)
    (hP : ∀ x : g, x ∈ P ↔ ∀ i j, r i j → (E x).val i j = 0) :
    complexifiedLieSubalgebra Q = P := by
  ext x
  rw [mem_complexifiedLieSubalgebra_iff, hP, hQ, hQ]
  simp only [split_real_matrix_part]
  constructor
  · rintro ⟨hre, him⟩ i j hij
    exact Complex.ext (hre i j hij) (him i j hij)
  · intro h
    exact ⟨fun i j hij ↦ by rw [h i j hij, map_zero],
      fun i j hij ↦ by rw [h i j hij, map_zero]⟩

/-- The original split parabolic is the complexification of the real
matrix subalgebra preserving its flag. -/
theorem lemma47Split_real_parabolic_complexification : complexifiedLieSubalgebra p₀ = p :=
  complexified_eq_of_entry_vanishing p₀ p
    (fun i j ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j <
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i)
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)

/-- The original split Levi is the complexification of the real
matrix subalgebra preserving every split eigenspace. -/
theorem lemma47Split_real_levi_complexification : complexifiedLieSubalgebra l₀ = l :=
  complexified_eq_of_entry_vanishing l₀ l
    (fun i j ↦ OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i ≠
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j)
    (mem_lemma47SplitLeviMatrixLie c) (fun x ↦ mem_lemma47SplitLeviMatrixLie c (E x))

/-- The adjoint trace on a real Lie subalgebra extends to its complexification. -/
theorem complexified_adjoint_trace
    (Q : LieSubalgebra ℝ g₀) (P : LieSubalgebra ℂ g) (hP : complexifiedLieSubalgebra Q = P)
    (Y : Q) (X : P) (hX : X.val = (1 : ℂ) ⊗ₜ[ℝ] Y.val) :
    LinearMap.trace ℂ P (LieAlgebra.ad ℂ P X) =
      (LinearMap.trace ℝ Q (LieAlgebra.ad ℝ Q Y) : ℂ) := by
  let f := complexificationLieHom Q.incl
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) Q.incl.toLinearMap Subtype.val_injective
  let F : (ℂ ⊗[ℝ] Q) ≃ₗ⁅ℂ⁆ P :=
    (f.equivRangeOfInjective hf).trans (LieEquiv.ofEq f.range P (congrArg SetLike.coe hP))
  have hF : F ((1 : ℂ) ⊗ₜ[ℝ] Y) = X := by
    apply Subtype.ext
    change Q.incl.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y) = X.val
    rw [LinearMap.baseChange_tmul, hX]
    rfl
  have hA : LieAlgebra.ad ℂ (ℂ ⊗[ℝ] Q) ((1 : ℂ) ⊗ₜ[ℝ] Y) =
      (LieAlgebra.ad ℝ Q Y).baseChange ℂ :=
    LieModule.toEnd_baseChange ℝ ℂ Q Q Y
  rw [← hF, ← LieAlgebra.conj_ad_apply F, LinearMap.trace_conj', hA, LinearMap.trace_baseChange]
  rfl

private theorem splitRealLevi_trace_ad (X : l₀) :
    LinearMap.trace ℝ l₀ (LieAlgebra.ad ℝ l₀ X) = 0 := by
  let θ := symplecticNegativeTranspose (ι := Fin n)
  let B := (killingForm ℝ g₀).restrict (l₀).toSubmodule
  have hSym : B.IsSymm := ⟨fun Y Z ↦ LieModule.traceForm_comm ℝ g₀ g₀ Y.val Z.val⟩
  have hθ (Y : l₀) : θ Y.val ∈ l₀ := by
    apply (mem_lemma47SplitLeviMatrixLie c _).mpr
    intro i j hij
    change -Y.val.val j i = 0
    rw [(mem_lemma47SplitLeviMatrixLie c Y.val).mp Y.property j i (Ne.symm hij), neg_zero]
  have hB : B.Nondegenerate := hSym.isRefl.nondegenerate_iff_separatingLeft.mpr (by
    intro Y hY
    by_contra hn
    have hn' : Y.val ≠ 0 := fun hy ↦ hn (Subtype.ext hy)
    have hp := (symplecticNegativeTranspose_isCartan n).2 Y.val hn'
    exact (ne_of_gt hp) (neg_eq_zero.mpr (hY ⟨θ Y.val, hθ Y⟩)))
  exact trace_eq_zero_of_bilinForm_skew B hB (LieAlgebra.ad ℝ l₀ X)
    (fun Y Z ↦ LieModule.traceForm_apply_lie_apply' ℝ g₀ g₀ X.val Y.val Z.val)

/-- Every adjoint endomorphism of the enlarged split Levi has trace zero. -/
theorem lemma47SplitLevi_trace_ad (X : l) :
    LinearMap.trace ℂ l (LieAlgebra.ad ℂ l X) = 0 := by
  let T := (LinearMap.trace ℂ (l)).comp (LieAlgebra.ad ℂ (l)).toLinearMap
  change T X = 0
  have h := lemma47Split_real_levi_complexification c
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff l₀ X.val).mp (h.symm ▸ X.property)
  let lift (Y : l₀) : l := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, h ▸ ⟨(1 : ℂ) ⊗ₜ[ℝ] Y, rfl⟩⟩
  have ht (Y : l₀) : T (lift Y) = 0 := by
    change LinearMap.trace ℂ l (LieAlgebra.ad ℂ l (lift Y)) = 0
    rw [complexified_adjoint_trace l₀ l h Y (lift Y) rfl, splitRealLevi_trace_ad c, Complex.ofReal_zero]
  let R : l₀ := ⟨_, hr⟩
  let S : l₀ := ⟨_, hi⟩
  have hX : X = lift R + Complex.I • lift S := by
    apply Subtype.ext
    change X.val = (1 : ℂ) ⊗ₜ[ℝ] R.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] S.val)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact complexification_eq_parts X.val
  rw [hX, map_add, map_smul, ht, ht, smul_zero, add_zero]

local notation "q₀" => lemma47SplitLeviProjection (S := ℝ) c
local notation "u₀" => (q₀).ker

/-- The adjoint action of the real parabolic on the kernel of its Levi
projection. -/
def lemma47SplitRadicalAdjoint (X : p₀) : Module.End ℝ u₀ :=
  ((LieAlgebra.ad ℝ p₀ X).comp (u₀).incl.toLinearMap).codRestrict (u₀).toSubmodule (fun v ↦ by
    have hv : (q₀) v.val = 0 := v.property
    change (q₀) ⁅X, v.val⁆ = 0
    rw [(q₀).map_lie, hv, lie_zero])

/-- The adjoint trace of the real split parabolic equals the trace on
the kernel of its Levi projection. The adjoint trace on the Levi
quotient vanishes. -/
theorem lemma47SplitReal_trace_ad_eq_radical (X : p₀) :
    LinearMap.trace ℝ p₀ (LieAlgebra.ad ℝ p₀ X) =
      LinearMap.trace ℝ u₀ (lemma47SplitRadicalAdjoint c X) := by
  let d := LieAlgebra.ad ℝ p₀ X
  let q := (q₀).toLinearMap
  let i := (u₀).incl.toLinearMap
  let s := (LieSubalgebra.inclusion (show l₀ ≤ p₀ from fun _ h ↦ h.1)).toLinearMap
  have hqs (Y : l₀) : q (s Y) = Y := lemma47SplitLeviProjection_retraction c Y
  let r : p₀ →ₗ[ℝ] u₀ := (LinearMap.id - s.comp q).codRestrict (u₀).toSubmodule (fun Y ↦ by
    change q (Y - s (q Y)) = 0
    rw [map_sub, hqs, sub_self])
  have hsplit : i.comp r + s.comp q = LinearMap.id := by
    apply LinearMap.ext
    intro Y
    change (Y - s (q Y)) + s (q Y) = Y
    exact sub_add_cancel _ _
  have hrad : r.comp (d.comp i) = lemma47SplitRadicalAdjoint c X := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have hz : q (d (i v)) = 0 := by
      change (q₀) ⁅X, v.val⁆ = 0
      rw [(q₀).map_lie, show (q₀) v.val = 0 from v.property, lie_zero]
    change d (i v) - s (q (d (i v))) = d (i v)
    rw [hz, map_zero, sub_zero]
  have hlevi : q.comp (d.comp s) = LieAlgebra.ad ℝ l₀ (q X) := by
    apply LinearMap.ext
    intro Y
    change (q₀) ⁅X, s Y⁆ = ⁅q X, Y⁆
    rw [(q₀).map_lie, show (q₀) (s Y) = Y from hqs Y]
    rfl
  calc
    LinearMap.trace ℝ p₀ d = LinearMap.trace ℝ p₀ (d.comp (i.comp r + s.comp q)) := by
      rw [hsplit, LinearMap.comp_id]
    _ = _ := by
      rw [LinearMap.comp_add, map_add]
      change LinearMap.trace ℝ p₀ ((d.comp i).comp r) +
        LinearMap.trace ℝ p₀ ((d.comp s).comp q) = _
      rw [LinearMap.trace_comp_comm' r (d.comp i), LinearMap.trace_comp_comm' q (d.comp s),
        hrad, hlevi, splitRealLevi_trace_ad c, add_zero]

/-- Bracketing with the signed grading diagonal maps the radical onto
itself. In particular, every element of the radical is a bracket in the
real split parabolic. -/
theorem lemma47SplitRadical_exists_surjective_ad :
    ∃ H : p₀, Function.Surjective (lemma47SplitRadicalAdjoint c H) := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
  have hw : w = symplecticDiagonalCoordinate c := by
    funext i
    cases i <;> simp [w, OrdinaryInduction.splitDiagonalWeights, symplecticDiagonalCoordinate]
  let H : p₀ := ⟨⟨Matrix.diagonal w, hw.symm ▸ diagonal_symplectic_mem c⟩,
    Matrix.blockTriangular_diagonal w⟩
  refine ⟨H, LinearMap.surjective_of_injective ?_⟩
  apply (injective_iff_map_eq_zero (lemma47SplitRadicalAdjoint c H)).mpr
  intro Y hY
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext i k
  change Y.val.val.val i k = 0
  by_cases he : w i = w k
  · exact (lemma47SplitLeviProjection_ker c Y.val).mp Y.property i k he.le
  · have hz := congrArg (fun Z : u₀ ↦ Z.val.val.val i k) hY
    change ⁅Matrix.diagonal w, Y.val.val.val⁆ i k = 0 at hz
    rw [symplectic_diagonal_bracket_entry] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)

/-- The algebraic half-density on a real split parabolic tangent is
one half of the real parabolic adjoint trace. -/
theorem lemma47SplitRealParabolicTangent_halfDensity
    (Y : p₀) :
    (lemma47SplitNormalizedData c).halfDensity.differential (lemma47SplitRealParabolicTangent c Y) =
      (((LinearMap.trace ℝ p₀ (LieAlgebra.ad ℝ p₀ Y)) / 2 : ℝ) : ℂ) := by
  let N := lemma47SplitNormalizedData c
  let X := lemma47SplitRealParabolicTangent c Y
  let i := (LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n c)).toLinearMap
  have hi : ∀ W : l, N.parabolicData.projection (i W) = W :=
    lemma47OriginalSplitLeviProjection_retraction n c
  have hl : LinearMap.trace ℂ l (LieAlgebra.ad ℂ l (N.parabolicData.projection X)) = 0 :=
    lemma47SplitLevi_trace_ad c _
  have h := N.parabolicData.trace_ad_eq_radical_add_levi i hi X
  change LinearMap.trace ℂ p (LieAlgebra.ad ℂ p X) =
    LinearMap.trace ℂ N.parabolicData.radical.V (N.parabolicData.radical.action X) +
      LinearMap.trace ℂ l (LieAlgebra.ad ℂ l (N.parabolicData.projection X)) at h
  rw [hl, add_zero] at h
  have hc := complexified_adjoint_trace p₀ p (lemma47Split_real_parabolic_complexification c) Y X rfl
  change N.halfDensity.differential X = _
  rw [N.halfTrace, ← h, hc]
  push_cast
  ring

end ClassicalFPP.SectionFour
