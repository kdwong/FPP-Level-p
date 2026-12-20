import ClassicalFPP.SectionFourTrivialCoarsenedLevi
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.RealMatrixLogDet
import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.Data.Prod.Lex

/-! The projection of the real split flag parabolic to its actual Levi. -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (c : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "M" => Matrix Ax Ax ℝ
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
local notation "P" => symplecticSplitFlagParabolic c
local notation "J₀" => Matrix.J (Fin n) ℝ

private def splitLeviPart (X : M) : M := fun i j ↦ if w i = w j then X i j else 0

private theorem splitLeviPart_one : splitLeviPart c (1 : M) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [splitLeviPart]
  · simp [splitLeviPart, h]

private theorem splitLeviPart_mul (X Y : M)
    (hX : X.BlockTriangular (fun i ↦ -w i)) (hY : Y.BlockTriangular (fun i ↦ -w i)) :
    splitLeviPart c (X * Y) = splitLeviPart c X * splitLeviPart c Y := by
  ext i j
  by_cases h : w i = w j
  · change (if w i = w j then (X * Y) i j else 0) = _
    rw [if_pos h, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : w i = w k
    · simp [splitLeviPart, hk, hk.symm.trans h]
    · simp only [splitLeviPart, if_neg hk, zero_mul]
      rcases lt_or_gt_of_ne hk with hx | hy
      · rw [hX (neg_lt_neg hx), zero_mul]
      · rw [hY (neg_lt_neg (h ▸ hy)), mul_zero]
  · change (if w i = w j then (X * Y) i j else 0) = _
    rw [if_neg h, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : w i = w k
    · simp [splitLeviPart, hk, show w k ≠ w j from fun he ↦ h (hk.trans he)]
    · simp [splitLeviPart, hk]

private theorem symplecticAdjoint_blocks (X : M) :
    (-J₀) * X.transpose * J₀ =
      Matrix.fromBlocks X.toBlocks₂₂.transpose (-X.toBlocks₁₂.transpose)
        (-X.toBlocks₂₁.transpose) X.toBlocks₁₁.transpose := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, Matrix.fromBlocks_transpose]
  simp [Matrix.J, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]

private theorem splitLeviPart_symplecticAdjoint (X : M) :
    splitLeviPart c ((-J₀) * X.transpose * J₀) =
      (-J₀) * (splitLeviPart c X).transpose * J₀ := by
  rw [symplecticAdjoint_blocks, symplecticAdjoint_blocks]
  ext (i | i) (j | j)
  · change (if c i = c j then X (.inr j) (.inr i) else 0) =
      if -c j = -c i then X (.inr j) (.inr i) else 0
    by_cases h : c i = c j
    · simp [h]
    · simp [h, Ne.symm h]
  · change (if c i = -c j then -X (.inl j) (.inr i) else 0) =
      -(if c j = -c i then X (.inl j) (.inr i) else 0)
    have he : c i = -c j ↔ c j = -c i := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    by_cases h : c i = -c j
    · rw [if_pos h, if_pos (he.mp h)]
    · rw [if_neg h, if_neg (fun hh ↦ h (he.mpr hh)), neg_zero]
  · change (if -c i = c j then -X (.inr j) (.inl i) else 0) =
      -(if -c j = c i then X (.inr j) (.inl i) else 0)
    have he : -c i = c j ↔ -c j = c i := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    by_cases h : -c i = c j
    · rw [if_pos h, if_pos (he.mp h)]
    · rw [if_neg h, if_neg (fun hh ↦ h (he.mpr hh)), neg_zero]
  · change (if -c i = -c j then X (.inl j) (.inl i) else 0) =
      if c j = c i then X (.inl j) (.inl i) else 0
    by_cases h : c i = c j
    · simp [h]
    · simp [h, Ne.symm h]

private theorem splitLeviPart_mem_symplectic (g : P) :
    splitLeviPart c g.val.val ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  have h : (g⁻¹).val.val * g.val.val = 1 := congrArg (fun x : P ↦ x.val.val) (inv_mul_cancel g)
  have he := congrArg (splitLeviPart c) h
  rw [splitLeviPart_mul c _ _ (g⁻¹).property g.property, splitLeviPart_one] at he
  change splitLeviPart c (g.val⁻¹).val * splitLeviPart c g.val.val = 1 at he
  rw [SymplecticGroup.coe_inv, splitLeviPart_symplecticAdjoint] at he
  apply SymplecticGroup.mem_iff'.mpr
  have hJ := congrArg (fun A : M ↦ J₀ * A) he
  have hJJ : J₀ * (-J₀) = 1 := by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  rw [Matrix.mul_one, ← Matrix.mul_assoc J₀, ← Matrix.mul_assoc J₀,
    ← Matrix.mul_assoc J₀ (-J₀), hJJ, Matrix.one_mul] at hJ
  exact hJ

/-- Projection to the real split Levi retains the equal-weight matrix
blocks and is a homomorphism of the original real groups. -/
def splitFlagLeviRetraction : P →* ↥(P ⊓ symplecticSplitFlagParabolic (-c)) where
  toFun g :=
    ⟨⟨splitLeviPart c g.val.val, splitLeviPart_mem_symplectic c g⟩,
      (mem_symplecticSplitFlagLevi_iff_commute c _).mpr
        ((commute_realDiagonal_iff_support w _).mpr
          (fun _ _ hij ↦ if_neg hij))⟩
  map_one' := Subtype.ext (Subtype.ext (splitLeviPart_one c))
  map_mul' g h := Subtype.ext (Subtype.ext (splitLeviPart_mul c _ _ g.property h.property))

theorem splitFlagLeviRetraction_apply (g : P) (i j : Ax) :
    (splitFlagLeviRetraction c g).val.val i j = if w i = w j then g.val.val i j else 0 := rfl

/-- The projection is the identity on the Levi subgroup. -/
theorem splitFlagLeviRetraction_retraction (g : ↥(P ⊓ symplecticSplitFlagParabolic (-c))) :
    splitFlagLeviRetraction c ⟨g.val, g.property.1⟩ = g := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [splitFlagLeviRetraction_apply]
  split
  · rfl
  · rename_i hij
    symm
    exact (commute_realDiagonal_iff_support w _).mp
      ((mem_symplecticSplitFlagLevi_iff_commute c g.val).mp g.property) i j hij

/-- The differential of the actual Levi projection is the real split
Levi projection, in the defining matrix coordinates. -/
theorem splitFlagLeviRetraction_hasDerivAt
    (γ : ℝ → P) (s : ℝ) (Y : lemma47SplitParabolicMatrixLie (S := ℝ) c)
    (hY : HasDerivAt (fun t ↦ (γ t).val.val) Y.val.val s) :
    HasDerivAt (fun t ↦ (splitFlagLeviRetraction c (γ t)).val.val)
      (lemma47SplitLeviProjection c Y).val.val s := by
  let R : M →ₗ[ℝ] M :=
    { toFun := splitLeviPart c
      map_add' X Z := by
        ext i j
        by_cases h : w i = w j <;> simp [splitLeviPart, h]
      map_smul' a X := by
        ext i j
        by_cases h : w i = w j <;> simp [splitLeviPart, h] }
  exact R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hY

section Kernel

local notation "L" => ↥(P ⊓ symplecticSplitFlagParabolic (-c))
local notation "N" => ↥(splitFlagLeviRetraction c).ker

/-- The matrices in the kernel of the real Levi retraction are unipotent.
In the defining representation the difference from the identity is
nilpotent with exponent at most the dimension of the representation. -/
theorem splitFlagLeviRetraction_ker_pow_card (u : N) :
    (u.val.val.val - 1) ^ Fintype.card Ax = (0 : M) := by
  let dAx : DecidableEq Ax := inferInstance
  let g := u.val
  have hu : splitFlagLeviRetraction c g = 1 := u.property
  have he (i j : Ax) (h : w i = w j) : g.val.val i j = (1 : M) i j := by
    have hh := congrArg (fun v : L ↦ v.val.val i j) hu
    rwa [splitFlagLeviRetraction_apply, if_pos h] at hh
  let f := Fintype.equivFin Ax
  let k (i : Ax) : Lex (ℝ × Fin (Fintype.card Ax)) := toLex (-(w i), f i)
  have hk : Function.Injective k := fun _ _ h ↦ f.injective (congrArg (fun x ↦ (ofLex x).2) h)
  let ord : LinearOrder Ax := LinearOrder.lift' k hk
  let D : M := g.val.val - 1
  have ht : ∀ {i j : Ax}, k j < k i → D i j = 0 := by
    intro i j hij
    change toLex (-(w j), f j) < toLex (-(w i), f i) at hij
    rcases Prod.Lex.toLex_lt_toLex.mp hij with h | ⟨h, _⟩
    · have hne : i ≠ j := fun hh ↦ (lt_irrefl _ (by simpa only [hh] using h))
      have hg := g.property (i := i) (j := j) h
      change g.val.val i j - (1 : M) i j = 0
      rw [hg, Matrix.one_apply_ne hne, sub_self]
    · change g.val.val i j - (1 : M) i j = 0
      rw [he i j (neg_injective h.symm), sub_self]
  have hd (i : Ax) : D i i = 0 := by
    change g.val.val i i - (1 : M) i i = 0
    rw [he i i rfl, sub_self]
  let eqOrd : DecidableEq Ax := @LinearOrder.toDecidableEq Ax ord
  let power (d : DecidableEq Ax) : M := letI := d; D ^ Fintype.card Ax
  have hp : power eqOrd = 0 := by
    refine @Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero Ax ℝ _ _ ord D ?_ hd
    intro i j hij
    exact ht (i := i) (j := j) hij
  rw [show eqOrd = dAx from Subsingleton.elim _ _] at hp
  exact hp

/-- The real Levi retraction, for the subgroup topologies from the
defining matrices, is continuous. -/
theorem continuous_splitFlagLeviRetraction : Continuous (splitFlagLeviRetraction c) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  have hg : Continuous (fun g : P ↦ g.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply continuous_matrix
  intro i j
  change Continuous (fun g : P ↦ if w i = w j then g.val.val i j else 0)
  by_cases h : w i = w j
  · simpa only [if_pos h] using hg.matrix_elem i j
  · simp only [if_neg h, continuous_const]

private local instance : IsTopologicalGroup (Matrix.symplecticGroup (Fin n) ℝ) := by
  let f := (Matrix.symplecticGroup (Fin n) ℝ).subtype.toHomUnits
  apply Topology.IsInducing.topologicalGroup f
  have h : Topology.IsEmbedding ((fun x : Mˣ ↦ (x : M)) ∘ f) :=
    Topology.IsEmbedding.subtypeVal
  exact ((Units.isOpenEmbedding_val (R := M)).isEmbedding.of_comp_iff.mp h).isInducing

/-- Multiplication identifies the split flag parabolic with the product,
as spaces, of the unipotent kernel and the real Levi. -/
def splitFlagLeviProduct : N × L ≃ₜ P := by
  let r := splitFlagLeviRetraction c
  let j : L →* P := Subgroup.inclusion inf_le_left
  have hj : ∀ l, r (j l) = l := splitFlagLeviRetraction_retraction c
  have hu (g : P) : g * (j (r g))⁻¹ ∈ r.ker := by
    change r (g * (j (r g))⁻¹) = 1
    rw [map_mul, map_inv, hj, mul_inv_cancel]
  refine
    { toFun := fun x ↦ x.1.val * j x.2
      invFun := fun g ↦ (⟨g * (j (r g))⁻¹, hu g⟩, r g)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro ⟨u, l⟩
    have h : r (u.val * j l) = l := by rw [map_mul, hj, show r u.val = 1 from u.property, one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change (u.val * j l) * (j (r (u.val * j l)))⁻¹ = u.val
      rw [h, mul_assoc, mul_inv_cancel, mul_one]
    · exact h
  · intro g
    change (g * (j (r g))⁻¹) * j (r g) = g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  · have hj' : Continuous j := continuous_induced_rng.mpr continuous_subtype_val
    exact (continuous_subtype_val.comp continuous_fst).mul (hj'.comp continuous_snd)
  · have hr : Continuous r := continuous_splitFlagLeviRetraction c
    have hj' : Continuous j := continuous_induced_rng.mpr continuous_subtype_val
    exact ((continuous_id.mul (hj'.comp hr).inv).subtype_mk _).prodMk hr

theorem splitFlagLeviProduct_apply (x : N × L) :
    splitFlagLeviProduct c x = x.1.val * ⟨x.2.val, x.2.property.1⟩ := rfl

end Kernel

end ClassicalFPP.SectionFour
