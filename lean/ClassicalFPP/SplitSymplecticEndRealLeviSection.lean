import ClassicalFPP.SplitSymplecticEndRealLeviCoordinates

/-! A block-diagonal section of the real symplectic line parabolic's
Levi projection. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (m : ℕ)
local notation "Vbig" => (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ
local notation "Vsmall" => (Fin m ⊕ Fin m) → ℝ
local notation "i₀" => (0 : Fin (m + 1))

/-- The symplectic pairing separates into the distinguished hyperbolic
plane and the lower-rank symplectic pairing. -/
theorem realLinePairDecompose (v w : Vbig) :
    dotProduct v (J (Fin (m + 1)) ℝ *ᵥ w) =
      v (Sum.inr i₀) * w (Sum.inl i₀) -
        v (Sum.inl i₀) * w (Sum.inr i₀) +
          dotProduct (realLowerCoordinates m v)
            (J (Fin m) ℝ *ᵥ realLowerCoordinates m w) := by
  rw [J_pair_sum (m + 1), J_pair_sum m]
  simp [Fin.sum_univ_succ, realLowerCoordinates]
  ring

/-- Block-diagonal action on the distinguished hyperbolic plane and the
lower-rank symplectic complement. -/
def realLeviBlockVector (a : ℝˣ) (h : symplecticGroup (Fin m) ℝ)
    (v : Vbig) : Vbig :=
  let u := h.val *ᵥ realLowerCoordinates m v
  Sum.elim
    (Fin.cons ((a : ℝ) * v (Sum.inl i₀)) (fun j => u (Sum.inl j)))
    (Fin.cons ((a⁻¹ : ℝ) * v (Sum.inr i₀)) (fun j => u (Sum.inr j)))

theorem realLeviBlockVector_inl_zero (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) (v : Vbig) :
    realLeviBlockVector m a h v (Sum.inl i₀) =
      (a : ℝ) * v (Sum.inl i₀) := by
  simp [realLeviBlockVector]

theorem realLeviBlockVector_inr_zero (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) (v : Vbig) :
    realLeviBlockVector m a h v (Sum.inr i₀) =
      (a⁻¹ : ℝ) * v (Sum.inr i₀) := by
  simp [realLeviBlockVector]

theorem realLowerCoordinates_blockVector (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) (v : Vbig) :
    realLowerCoordinates m (realLeviBlockVector m a h v) =
      h.val *ᵥ realLowerCoordinates m v := by
  funext j
  rcases j with j | j <;> simp [realLowerCoordinates, realLeviBlockVector]

private theorem realLowerCoordinates_add (v w : Vbig) :
    realLowerCoordinates m (v + w) =
      realLowerCoordinates m v + realLowerCoordinates m w := by
  funext j
  rcases j with j | j <;> rfl

private theorem realLowerCoordinates_smul (r : ℝ) (v : Vbig) :
    realLowerCoordinates m (r • v) = r • realLowerCoordinates m v := by
  funext j
  rcases j with j | j <;> rfl

/-- The block-diagonal action is real-linear. -/
def realLeviBlockLinear (a : ℝˣ) (h : symplecticGroup (Fin m) ℝ) :
    Vbig →ₗ[ℝ] Vbig where
  toFun := realLeviBlockVector m a h
  map_add' v w := by
    funext j
    rcases j with j | j <;>
      induction j using Fin.cases with
      | zero => simp [realLeviBlockVector, mul_add]
      | succ j => simp [realLeviBlockVector, realLowerCoordinates_add, Matrix.mulVec_add]
  map_smul' r v := by
    funext j
    rcases j with j | j <;>
      induction j using Fin.cases with
      | zero => simp [realLeviBlockVector]; ring
      | succ j => simp [realLeviBlockVector, realLowerCoordinates_smul,
          Matrix.mulVec_smul]

private theorem lower_symplectic_pair (h : symplecticGroup (Fin m) ℝ)
    (v w : Vsmall) :
    dotProduct (h.val *ᵥ v) (J (Fin m) ℝ *ᵥ (h.val *ᵥ w)) =
      dotProduct v (J (Fin m) ℝ *ᵥ w) := by
  have hs := SymplecticGroup.mem_iff'.mp h.property
  calc
    _ = dotProduct v (h.val.transpose *ᵥ
          (J (Fin m) ℝ *ᵥ (h.val *ᵥ w))) := by
      rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = dotProduct v (J (Fin m) ℝ *ᵥ w) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hs]

theorem realLeviBlockVector_symplectic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) (v w : Vbig) :
    dotProduct (realLeviBlockVector m a h v)
      (J (Fin (m + 1)) ℝ *ᵥ realLeviBlockVector m a h w) =
        dotProduct v (J (Fin (m + 1)) ℝ *ᵥ w) := by
  rw [realLinePairDecompose m, realLinePairDecompose m,
    realLeviBlockVector_inl_zero, realLeviBlockVector_inr_zero,
    realLeviBlockVector_inl_zero, realLeviBlockVector_inr_zero,
    realLowerCoordinates_blockVector, realLowerCoordinates_blockVector,
    lower_symplectic_pair]
  simp [mul_assoc, mul_left_comm, mul_comm]

theorem realLeviBlockLinear_matrix_mem (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    LinearMap.toMatrix' (realLeviBlockLinear m a h) ∈
      symplecticGroup (Fin (m + 1)) ℝ := by
  rw [SymplecticGroup.mem_iff']
  apply Matrix.toBilin'.injective
  rw [← Matrix.toBilin'_comp]
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simpa [realLeviBlockLinear, Matrix.toBilin'_apply', Matrix.toLin'_toMatrix',
    LinearMap.BilinForm.comp_apply] using
    realLeviBlockVector_symplectic m a h v w

/-- The block-diagonal symplectic matrix in the original rank. -/
def realLeviBlockSymplectic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    symplecticGroup (Fin (m + 1)) ℝ :=
  ⟨LinearMap.toMatrix' (realLeviBlockLinear m a h),
    realLeviBlockLinear_matrix_mem m a h⟩

theorem realLeviBlockVector_line (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    realLeviBlockVector m a h
      (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) =
      (a : ℝ) • (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) := by
  have hz : realLowerCoordinates m
      (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) = 0 := by
    funext j
    rcases j with j | j <;> simp [realLowerCoordinates]
  funext j
  rcases j with j | j <;>
    induction j using Fin.cases with
    | zero => simp [realLeviBlockVector]
    | succ j => simp [realLeviBlockVector, hz]

/-- The block-diagonal lift lies in the original real-line parabolic. -/
def realLeviBlockParabolic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    realLineParabolic (m + 1) i₀ :=
  ⟨realLeviBlockSymplectic m a h,
    mem_realLineParabolic_of (m + 1) i₀ (realLeviBlockSymplectic m a h)
      (a : ℝ) (by
        change LinearMap.toMatrix' (realLeviBlockLinear m a h) *ᵥ
          (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) = _
        rw [LinearMap.toMatrix'_mulVec]
        exact realLeviBlockVector_line m a h)⟩

theorem realLineScalar_blockParabolic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    realLineScalar (m + 1) i₀ (realLeviBlockParabolic m a h) = (a : ℝ) := by
  have he := congrFun (realLineScalar_action (m + 1) i₀
    (realLeviBlockParabolic m a h)) (Sum.inl i₀)
  have hb : (realLeviBlockParabolic m a h).val.val *ᵥ
      (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) =
      (a : ℝ) • (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) := by
    change LinearMap.toMatrix' (realLeviBlockLinear m a h) *ᵥ _ = _
    rw [LinearMap.toMatrix'_mulVec]
    exact realLeviBlockVector_line m a h
  have hb' := congrFun hb (Sum.inl i₀)
  simpa [realLeviBlockParabolic, realLeviBlockSymplectic,
    realLineScalar, Pi.smul_apply, Pi.single_apply] using he.symm.trans hb'

theorem realLineCharacter_blockParabolic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    realLineCharacter (m + 1) i₀ (realLeviBlockParabolic m a h) = a := by
  apply Units.ext
  exact realLineScalar_blockParabolic m a h

theorem realLeviLowerAction_blockParabolic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) (v : Vsmall) :
    realLeviLowerAction m (realLeviBlockParabolic m a h) v =
      h.val *ᵥ v := by
  rw [realLeviLowerAction_apply, realLeviLowerEquiv_symm_apply]
  change realLeviLowerEquiv m
    ⟦realLinePerpAction (m + 1) i₀ (realLeviBlockParabolic m a h)
      (realLowerVectorLinear m v)⟧ = _
  rw [realLeviLowerEquiv_apply_mk]
  change realLowerCoordinates m
    (LinearMap.toMatrix' (realLeviBlockLinear m a h) *ᵥ realLowerVector m v) = _
  rw [LinearMap.toMatrix'_mulVec]
  change realLowerCoordinates m (realLeviBlockVector m a h (realLowerVector m v)) = _
  rw [realLowerCoordinates_blockVector, realLowerCoordinates_vector]

theorem realLeviLowerGroupHom_blockParabolic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    realLeviLowerGroupHom m (realLeviBlockParabolic m a h) = h := by
  apply Subtype.ext
  change LinearMap.toMatrix' (realLeviLowerAction m
    (realLeviBlockParabolic m a h)) = h.val
  rw [← LinearMap.toMatrix'_toLin' h.val]
  congr 1
  apply LinearMap.ext
  intro v
  exact realLeviLowerAction_blockParabolic m a h v

theorem realLineLeviProjection_blockParabolic (a : ℝˣ)
    (h : symplecticGroup (Fin m) ℝ) :
    realLineLeviProjection m (realLeviBlockParabolic m a h) = (a, h) := by
  exact Prod.ext (realLineCharacter_blockParabolic m a h)
    (realLeviLowerGroupHom_blockParabolic m a h)

theorem realLineLeviProjection_surjective :
    Function.Surjective (realLineLeviProjection m) := by
  rintro ⟨a, h⟩
  exact ⟨realLeviBlockParabolic m a h,
    realLineLeviProjection_blockParabolic m a h⟩

private theorem realLeviBlockVector_one (v : Vbig) :
    realLeviBlockVector m 1 1 v = v := by
  funext j
  rcases j with j | j <;>
    induction j using Fin.cases with
    | zero => simp [realLeviBlockVector]
    | succ j => simp [realLeviBlockVector, realLowerCoordinates]

private theorem realLeviBlockVector_mul (a b : ℝˣ)
    (h k : symplecticGroup (Fin m) ℝ) (v : Vbig) :
    realLeviBlockVector m (a * b) (h * k) v =
      realLeviBlockVector m a h (realLeviBlockVector m b k v) := by
  funext j
  rcases j with j | j <;>
    induction j using Fin.cases with
    | zero => simp [realLeviBlockVector, mul_assoc, mul_comm]
    | succ j =>
      change ((h.val * k.val) *ᵥ realLowerCoordinates m v) _ =
        (h.val *ᵥ realLowerCoordinates m (realLeviBlockVector m b k v)) _
      rw [realLowerCoordinates_blockVector]
      simp only [Matrix.mulVec_mulVec]

theorem realLeviBlockParabolic_one :
    realLeviBlockParabolic m 1 1 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change LinearMap.toMatrix' (realLeviBlockLinear m 1 1) = 1
  rw [← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro v
  exact realLeviBlockVector_one m v

theorem realLeviBlockParabolic_mul (a b : ℝˣ)
    (h k : symplecticGroup (Fin m) ℝ) :
    realLeviBlockParabolic m (a * b) (h * k) =
      realLeviBlockParabolic m a h * realLeviBlockParabolic m b k := by
  apply Subtype.ext
  apply Subtype.ext
  change LinearMap.toMatrix' (realLeviBlockLinear m (a * b) (h * k)) =
    LinearMap.toMatrix' (realLeviBlockLinear m a h) *
      LinearMap.toMatrix' (realLeviBlockLinear m b k)
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro v
  exact realLeviBlockVector_mul m a b h k v

/-- The block-diagonal Levi subgroup is a section of the actual parabolic
Levi projection. -/
def realLineLeviSection :
    ℝˣ × symplecticGroup (Fin m) ℝ →*
      realLineParabolic (m + 1) i₀ where
  toFun ah := realLeviBlockParabolic m ah.1 ah.2
  map_one' := realLeviBlockParabolic_one m
  map_mul' ah bk := realLeviBlockParabolic_mul m ah.1 bk.1 ah.2 bk.2

theorem realLineLeviProjection_comp_section :
    (realLineLeviProjection m).comp (realLineLeviSection m) =
      MonoidHom.id (ℝˣ × symplecticGroup (Fin m) ℝ) := by
  apply MonoidHom.ext
  intro ah
  exact realLineLeviProjection_blockParabolic m ah.1 ah.2

end ClassicalFPP.SplitSymplecticEnd
