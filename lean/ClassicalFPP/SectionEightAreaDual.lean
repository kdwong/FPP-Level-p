import ClassicalFPP.SectionEightInvariantAreas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The perfect pairing between alternating tensors and alternating forms.
This identifies the invariant linear functionals in compact reciprocity
with the coefficients of the individual area forms. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Alternating matrices in the given ordered basis. -/
def alternating (ι : Type) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {B | Bᵀ = -B}
  zero_mem' := by simp
  add_mem' {X Y} (h : Xᵀ = -X) (k : Yᵀ = -Y) := by
    change (X + Y)ᵀ = -(X + Y)
    rw [transpose_add,h,k,neg_add]
  smul_mem' c X (h : Xᵀ = -X) := by
    change (c • X)ᵀ = -(c • X)
    rw [transpose_smul,h,smul_neg]

section Duality
variable {ι : Type} [Fintype ι]

/-- The action on the second exterior power. -/
def wedge (A : Matrix ι ι ℂ) : Module.End ℂ (alternating ι) where
  toFun X := ⟨A * X.val * Aᵀ,by
    change (A * X.val * Aᵀ)ᵀ = - (A * X.val * Aᵀ)
    rw [transpose_mul,transpose_transpose,transpose_mul,
      show X.valᵀ = -X.val from X.property,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]⟩
  map_add' X Y := by
    apply Subtype.ext
    change A * (X.val + Y.val) * Aᵀ = A * X.val * Aᵀ + A * Y.val * Aᵀ
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change A * (c • X.val) * Aᵀ = c • (A * X.val * Aᵀ)
    rw [Matrix.mul_smul,Matrix.smul_mul]

theorem wedge_mul (A B : Matrix ι ι ℂ) : wedge (A * B) = wedge A * wedge B := by
  ext X : 1
  apply Subtype.ext
  change (A * B) * X.val * (A * B)ᵀ = A * (B * X.val * Bᵀ) * Aᵀ
  simp only [transpose_mul,Matrix.mul_assoc]

/-- The bilinear pairing is normalized to take value one on each
coordinate wedge and the corresponding dual wedge. -/
def pairing (ι : Type) [Fintype ι] :
    alternating ι →ₗ[ℂ] Module.Dual ℂ (alternating ι) where
  toFun B := {
    toFun X := (B.valᵀ * X.val).trace / 2
    map_add' X Y := by
      change (B.valᵀ * (X.val + Y.val)).trace / 2 = _
      rw [Matrix.mul_add,trace_add,add_div]
    map_smul' c X := by
      change (B.valᵀ * (c • X.val)).trace / 2 = c * _
      rw [Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc] }
  map_add' B C := by
    ext X
    change ((B.val + C.val)ᵀ * X.val).trace / 2 =
      (B.valᵀ * X.val).trace / 2 + (C.valᵀ * X.val).trace / 2
    rw [transpose_add,Matrix.add_mul,trace_add,add_div]
  map_smul' c B := by
    ext X
    change ((c • B.val)ᵀ * X.val).trace / 2 = c * ((B.valᵀ * X.val).trace / 2)
    rw [transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]

theorem pairing_wedge (A : Matrix ι ι ℂ) (B X : alternating ι) :
    pairing ι B (wedge A X) = pairing ι (wedge Aᵀ B) X := by
  change (B.valᵀ * (A * X.val * Aᵀ)).trace / 2 =
    ((Aᵀ * B.val * Aᵀᵀ)ᵀ * X.val).trace / 2
  rw [trace_mul_cycle',transpose_transpose,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

variable [DecidableEq ι]

def basic (i j : ι) : alternating ι :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1,by
    change (Matrix.single i j (1:ℂ) - Matrix.single j i 1)ᵀ = _
    simp [Matrix.transpose_sub]⟩

theorem pairing_basic (B : alternating ι) (i j : ι) :
    pairing ι B (basic i j) = B.val i j := by
  change (B.valᵀ * (Matrix.single i j 1 - Matrix.single j i 1)).trace / 2 = _
  have h : B.val j i = -B.val i j :=
    congrFun (congrFun (show B.valᵀ = -B.val from B.property) i) j
  rw [Matrix.mul_sub,trace_sub,trace_mul_single,trace_mul_single,
    Matrix.transpose_apply,Matrix.transpose_apply,h]
  simp only [MulOpposite.op_one,one_smul]
  ring

theorem pairing_injective (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (pairing ι) := by
  intro B C h
  apply Subtype.ext
  ext i j
  rw [← pairing_basic B,← pairing_basic C,h]

def perfect (ι : Type) [Fintype ι] [DecidableEq ι] :
    alternating ι ≃ₗ[ℂ] Module.Dual ℂ (alternating ι) :=
  LinearEquiv.ofInjectiveOfFinrankEq (pairing ι) (pairing_injective ι) (by simp)

end Duality

variable {r δ : ℕ}
local notation "I" => Index r δ

def areaTensor (δ : ℕ) (y : Fin r → ℂ) : alternating (Index r δ) :=
  ⟨areas δ y,skew y⟩

/-- Evaluation on the coordinate wedge of the $i$-th plane recovers the
$i$-th area coefficient. -/
theorem pairing_plane (y : Fin r → ℂ) (i : Fin r) :
    pairing I (areaTensor δ y) (basic (.inl (0,i)) (.inl (1,i))) = y i := by
  rw [pairing_basic]
  exact coeff y i

/-- Invariant linear functionals on the exterior square are determined
freely by their values on the coordinate wedges of the two-planes. -/
theorem fixed_dual_iff (hδ : δ ≤ 1) (f : Module.Dual ℂ (alternating I)) :
    (∀ (A : Fin r → Plane) (z : Fin δ → ℂ),
      (∀ i, (A i)ᴴ * A i = 1 ∧ (A i).det = 1) → (∀ j, conj (z j) * z j = 1) →
      ∀ X, f (wedge (blocks A z) X) = f X) ↔
    ∃! y, f = pairing I (areaTensor δ y) := by
  obtain ⟨B,rfl⟩ := (perfect I).surjective f
  have h (A : Fin r → Plane) (z : Fin δ → ℂ) :
      (∀ X, perfect I B (wedge (blocks A z) X) = perfect I B X) ↔
        (blocks A z)ᵀ * B.val * blocks A z = B.val := by
    change (∀ X, pairing I B (wedge (blocks A z) X) = pairing I B X) ↔ _
    simp_rw [pairing_wedge]
    rw [← LinearMap.ext_iff,(pairing_injective I).eq_iff,Subtype.ext_iff]
    change ((blocks A z)ᵀ * B.val * (blocks A z)ᵀᵀ = B.val) ↔ _
    rw [transpose_transpose]
  simp_rw [h]
  have hb : B.valᵀ = -B.val := B.property
  have hB := fixed_iff hδ B.val
  rw [and_iff_right hb] at hB
  rw [hB]
  have he (y : Fin r → ℂ) :
      perfect I B = pairing I (areaTensor δ y) ↔ B.val = areas δ y := by
    change pairing I B = pairing I (areaTensor δ y) ↔ _
    rw [(pairing_injective I).eq_iff,Subtype.ext_iff]
    rfl
  simp_rw [he]

end ClassicalFPP.SectionEight.Areas
