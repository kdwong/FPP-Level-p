import ClassicalFPP.SectionFourPlaneCasimir
import ClassicalFPP.Sl2ExtremalSpectrum
import Mathlib.Algebra.Lie.Classical

/-! Highest weights and the actual orthogonal Casimir in Lemma 4.9. -/

noncomputable section
open scoped TensorProduct Matrix

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

abbrev compactLie := LieAlgebra.Orthogonal.so (Fin 3) ℂ

def compactRotation (a b : Fin 3) : compactLie :=
  ⟨rotation a b, (LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ (rotation a b)).mpr (rotation_transpose a b)⟩

def cartanH : compactLie := (-2 * Complex.I) • compactRotation 0 1
def raisingE : compactLie := compactRotation 0 2 + Complex.I • compactRotation 1 2
def loweringF : compactLie := -compactRotation 0 2 + Complex.I • compactRotation 1 2

theorem compact_rotation_brackets :
    ⁅compactRotation 0 1, compactRotation 0 2⁆ = -compactRotation 1 2 ∧
      ⁅compactRotation 0 1, compactRotation 1 2⁆ = compactRotation 0 2 ∧
      ⁅compactRotation 0 2, compactRotation 1 2⁆ = -compactRotation 0 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    simp [compactRotation, rotation, Ring.lie_def, sub_mul, mul_sub,
      Matrix.single_mul_single_of_ne] <;> abel

theorem compact_sl2 : IsSl2Triple cartanH raisingE loweringF := by
  obtain ⟨hAB, hAC, hBC⟩ := compact_rotation_brackets
  have hBA : ⁅compactRotation 0 2, compactRotation 0 1⁆ = compactRotation 1 2 := by
    rw [← lie_skew, hAB, neg_neg]
  have hCA : ⁅compactRotation 1 2, compactRotation 0 1⁆ = -compactRotation 0 2 := by
    rw [← lie_skew, hAC]
  have hCB : ⁅compactRotation 1 2, compactRotation 0 2⁆ = compactRotation 0 1 := by
    rw [← lie_skew, hBC, neg_neg]
  constructor
  · intro h
    have he := congrArg (fun X : compactLie ↦ X.val 0 1) h
    norm_num [cartanH, compactRotation, rotation, Matrix.single] at he
  all_goals
    simp only [cartanH, raisingE, loweringF, add_lie, lie_add, smul_lie, lie_smul,
      lie_neg, lie_self, hAB, hAC, hBC, hCB, smul_zero,
      zero_add, add_zero, two_smul]
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem compactLie_coordinates (X : compactLie) :
    X = X.val 0 1 • compactRotation 0 1 + X.val 0 2 • compactRotation 0 2 +
      X.val 1 2 • compactRotation 1 2 := by
  have hs := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property
  have he (i j : Fin 3) : X.val j i = -X.val i j := congrFun (congrFun hs i) j
  have hd (i : Fin 3) : X.val i i = 0 := by
    have h := he i i
    linear_combination (1 / 2 : ℂ) * h
  apply Subtype.ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [compactRotation, rotation, Matrix.single, hd, he 0 1, he 0 2, he 1 2]

theorem compact_sl2_spans : compact_sl2.toLieSubalgebra ℂ = ⊤ := by
  apply top_unique
  intro X _
  apply IsSl2Triple.mem_toLieSubalgebra_iff.mpr
  refine ⟨X.val 0 2 / 2 - Complex.I * X.val 1 2 / 2,
    -X.val 0 2 / 2 - Complex.I * X.val 1 2 / 2, Complex.I * X.val 0 1 / 2, ?_⟩
  rw [compact_sl2.lie_e_f]
  calc
    X = X.val 0 1 • compactRotation 0 1 + X.val 0 2 • compactRotation 0 2 +
      X.val 1 2 • compactRotation 1 2 := compactLie_coordinates X
    _ = _ := by
      unfold cartanH raisingE loweringF
      match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

section Representation

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]

def compactCasimir : Module.End ℂ W :=
  orthogonalCasimir (LieModule.toEnd ℂ compactLie W (compactRotation 0 1))
    (LieModule.toEnd ℂ compactLie W (compactRotation 0 2))
    (LieModule.toEnd ℂ compactLie W (compactRotation 1 2))

/-- The orthogonal normalization of the `sl₂` Casimir. -/
theorem compactCasimir_apply (w : W) :
    compactCasimir w = (1 / 4 : ℂ) • ⁅cartanH, ⁅cartanH, w⁆⁆ +
      (1 / 2 : ℂ) • (⁅raisingE, ⁅loweringF, w⁆⁆ + ⁅loweringF, ⁅raisingE, w⁆⁆) := by
  simp only [compactCasimir, orthogonalCasimir, LinearMap.neg_apply, LinearMap.add_apply,
    Module.End.mul_apply, LieModule.toEnd_apply_apply, cartanH, raisingE, loweringF,
    smul_lie, add_lie, neg_lie, lie_smul, lie_add, lie_neg, smul_smul]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem compactCasimir_on_highest_string (μ : ℂ) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v μ) (n : ℕ) :
    compactCasimir (((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v) =
      (μ * (μ + 2) / 4) • ((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v := by
  rw [compactCasimir_apply, P.lie_h_pow_toEnd_f, lie_smul, P.lie_h_pow_toEnd_f,
    P.lie_f_pow_toEnd_f, P.lie_e_pow_succ_toEnd_f]
  cases n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, P.lie_e, lie_zero, Nat.cast_zero, sub_zero,
      zero_add, one_mul, add_zero]
    module
  | succ n =>
    rw [P.lie_e_pow_succ_toEnd_f, lie_smul, P.lie_f_pow_toEnd_f]
    push_cast
    module

/-- The Casimir scalar is deduced from an irreducible highest-weight
representation, rather than imposed as a separate eigenvalue condition. -/
theorem compactCasimir_eq_of_highestWeight [LieModule.IsIrreducible ℂ compactLie W]
    (μ : ℂ) (v : W) (P : compact_sl2.HasPrimitiveVectorWith v μ) :
    compactCasimir (W := W) = (μ * (μ + 2) / 4) • LinearMap.id := by
  have hspan := Sl2Spectrum.highest_string_span compact_sl2 compact_sl2_spans μ v P
  ext w
  have hw : w ∈ Submodule.span ℂ (Set.range (fun n : ℕ ↦
      ((LieModule.toEnd ℂ compactLie W loweringF) ^ n) v)) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, rfl⟩ := hw
    exact compactCasimir_on_highest_string μ v P n
  | zero => simp
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul c x hx ih => simp only [map_smul, ih]

theorem compactCasimir_eq_degree [LieModule.IsIrreducible ℂ compactLie W]
    (k : ℂ) (v : W) (P : compact_sl2.HasPrimitiveVectorWith v (2 * k)) :
    compactCasimir (W := W) = (k * (k + 1)) • LinearMap.id := by
  rw [compactCasimir_eq_of_highestWeight (2 * k) v P]
  congr 1
  ring

end Representation

end ClassicalFPP.SectionFour.RealPlane
