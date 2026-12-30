import ClassicalFPP.SectionNineConnectedPieri
import ClassicalFPP.SectionSixSplitRho
import ClassicalFPP.SectionNineRealRoots

/-! The symmetric traceless matrices. The Cartan projection of an
off-diagonal unit is nonzero even at a weight twice a coordinate. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem projected_unit {i j : J} (hij : i ≠ j) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h,
      ⁅((T : P.k) : 𝔤),u⁆ = (C.coord i - C.coord j) T • u := by
  obtain ⟨X,hX⟩ := C.units i j hij
  refine ⟨X - θ X, ?_, ?_, ?_⟩
  · rw [cartan_noncompact_iff_complexTheta_neg (P := P),map_sub,
      parabolic_complexTheta_involutive (P := P) X, neg_sub]
  · intro h
    have he := C.theta X i j
    rw [← sub_eq_zero.mp h,hX] at he
    simp only [Matrix.single_apply, and_self, if_true] at he
    split at he <;> norm_num at he
  intro T
  have hb : ⁅((T : P.k) : 𝔤),X⁆ = (C.coord i - C.coord j) T • X := by
    apply C.injective
    ext k l
    rw [C.bracket,map_smul,Matrix.smul_apply,smul_eq_mul,hX,
      LinearMap.sub_apply,C.coord_eval,C.coord_eval]
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l; rfl
      simp [Matrix.single_apply,Ne.symm hl]
    simp [Matrix.single_apply,Ne.symm hk]
  have he := congrArg (θ) hb
  rw [LieEquiv.map_lie,(cartan_compact_iff_complexTheta_fixed P _).mp T.val.property,
    map_smul] at he
  change LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g₀) T.val.val (X - θ X) = _
  rw [map_sub,smul_sub]
  exact congrArg₂ (· - ·) hb he

theorem vector (μ : Fin n → ℕ) (v : Fin n → ℝ) (hv : Shift odd μ v) :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h, ⁅((T : P.k) : 𝔤),u⁆ = weight C.q v T • u := by
  cases hv with
  | diff i j h _ _ _ =>
    rw [map_sub]
    exact C.projected_unit (i := .inr (.inl i)) (j := .inr (.inl j)) (by simp [h.ne])
  | sum i j _ _ _ _ =>
    rw [map_add,← sub_neg_eq_add]
    exact C.projected_unit (i := .inr (.inl i)) (j := .inr (.inr j)) (by simp)
  | single i ho _ _ =>
    let k : Fin odd.toNat := ⟨0,by simp [ho]⟩
    simpa only [coord,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,sub_zero] using
      C.projected_unit (i := .inr (.inl i)) (j := .inl k) (by simp)

theorem spectrum (x : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (t : ℂ) (w : 𝔤) (_hp : w ∈ P.p) (hn : w ≠ 0)
    (hw : ⁅(((TypeC.diag C.q x : D.h) : P.k) : 𝔤),w⁆ = t • w) : t.re ≤ 2 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, C.phi w i j ≠ 0 := by
    by_contra! h
    apply hn
    apply C.injective
    rw [map_zero]
    exact Matrix.ext h
  have he := C.bracket (TypeC.diag C.q x) w i j
  rw [hw,map_smul,Matrix.smul_apply,smul_eq_mul,TypeC.diag,LinearEquiv.apply_symm_apply] at he
  have h (k : J) : |(entries (fun i ↦ (x i : ℂ)) k).re| ≤ 1 := by
    rcases k with k|(k|k)
    · simp [entries]
    all_goals rcases hx k with hk|hk <;> simp [entries,hk]
  rw [mul_right_cancel₀ hij he,Complex.sub_re]
  linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

def coordinates : Coordinates D n odd where
  q := C.q
  roots := C.roots
  vector := C.vector
  spectrum := C.spectrum

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
