import ClassicalFPP.SplitSymplecticEndRealLeviForm

/-! Coordinates on the symplectic quotient of the first real isotropic line. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (m : ℕ)
local notation "Vbig" => (Fin (m + 1) ⊕ Fin (m + 1)) → ℝ
local notation "Vsmall" => (Fin m ⊕ Fin m) → ℝ
local notation "i₀" => (0 : Fin (m + 1))

/-- The coordinates away from the distinguished symplectic pair. -/
def realLowerCoordinates (v : Vbig) : Vsmall :=
  fun a => match a with
    | Sum.inl j => v (Sum.inl j.succ)
    | Sum.inr j => v (Sum.inr j.succ)

/-- Extend the lower-rank coordinates by zero in the two omitted positions. -/
def realLowerVector (v : Vsmall) : Vbig :=
  Sum.elim (Fin.cons 0 (fun j => v (Sum.inl j)))
    (Fin.cons 0 (fun j => v (Sum.inr j)))

theorem realLowerCoordinates_vector (v : Vsmall) :
    realLowerCoordinates m (realLowerVector m v) = v := by
  funext a
  rcases a with j | j <;> simp [realLowerCoordinates, realLowerVector]

theorem realLowerVector_mem_perp (v : Vsmall) :
    realLowerVector m v ∈ realLinePerp (m + 1) i₀ := by
  change realLinePerpFunctional (m + 1) i₀ (realLowerVector m v) = 0
  simp [realLinePerpFunctional, realLowerVector]

/-- The coordinate inclusion into the perpendicular of the first line. -/
def realLowerVectorLinear : Vsmall →ₗ[ℝ] realLinePerp (m + 1) i₀ where
  toFun v := ⟨realLowerVector m v, realLowerVector_mem_perp m v⟩
  map_add' v w := by
    apply Subtype.ext
    funext a
    rcases a with j | j <;>
      induction j using Fin.cases with
      | zero => simp [realLowerVector]
      | succ j => simp [realLowerVector]
  map_smul' r v := by
    apply Subtype.ext
    funext a
    rcases a with j | j <;>
      induction j using Fin.cases with
      | zero => simp [realLowerVector]
      | succ j => simp [realLowerVector]

/-- Restriction of the perpendicular coordinates to the lower-rank space. -/
def realLowerCoordinatesLinear :
    realLinePerp (m + 1) i₀ →ₗ[ℝ] Vsmall where
  toFun v := realLowerCoordinates m v.val
  map_add' v w := by
    funext a
    rcases a with j | j <;> rfl
  map_smul' r v := by
    funext a
    rcases a with j | j <;> rfl

theorem realLowerCoordinatesLine_zero :
    realLowerCoordinatesLinear m
      ⟨Pi.single (Sum.inl i₀) (1 : ℝ), realLine_mem_perp (m + 1) i₀⟩ = 0 := by
  funext a
  rcases a with j | j <;>
    simp [realLowerCoordinatesLinear, realLowerCoordinates]

theorem realLineInsidePerp_le_lowerCoordinates_ker :
    realLineInsidePerp (m + 1) i₀ ≤ (realLowerCoordinatesLinear m).ker := by
  apply Submodule.span_le.mpr
  intro v hv
  have hv' : v = (⟨Pi.single (Sum.inl i₀) (1 : ℝ),
      realLine_mem_perp (m + 1) i₀⟩ : realLinePerp (m + 1) i₀) :=
    Set.mem_singleton_iff.mp hv
  subst v
  exact LinearMap.mem_ker.mpr (realLowerCoordinatesLine_zero m)

/-- Coordinates on the complementary symplectic quotient. -/
def realLeviLowerCoordinates :
    ((realLinePerp (m + 1) i₀) ⧸ realLineInsidePerp (m + 1) i₀) →ₗ[ℝ] Vsmall :=
  (realLineInsidePerp (m + 1) i₀).liftQ
    (realLowerCoordinatesLinear m) (realLineInsidePerp_le_lowerCoordinates_ker m)

theorem realLeviLowerCoordinates_mk (v : realLinePerp (m + 1) i₀) :
    realLeviLowerCoordinates m ⟦v⟧ = realLowerCoordinates m v.val := rfl

theorem realLeviLowerCoordinates_surjective :
    Function.Surjective (realLeviLowerCoordinates m) := by
  intro v
  refine ⟨⟦realLowerVectorLinear m v⟧, ?_⟩
  change realLowerCoordinates m (realLowerVector m v) = v
  exact realLowerCoordinates_vector m v

private theorem realLowerCoordinates_ker_line
    (v : realLinePerp (m + 1) i₀)
    (hv : realLowerCoordinates m v.val = 0) :
    v ∈ realLineInsidePerp (m + 1) i₀ := by
  have hL (j : Fin m) : v.val (Sum.inl j.succ) = 0 := by
    have h := congrFun hv (Sum.inl j)
    exact h
  have hR (j : Fin m) : v.val (Sum.inr j.succ) = 0 := by
    have h := congrFun hv (Sum.inr j)
    exact h
  have hR0 : v.val (Sum.inr i₀) = 0 := v.property
  have heq : v.val = v.val (Sum.inl i₀) •
      (Pi.single (Sum.inl i₀) (1 : ℝ) : Vbig) := by
    funext a
    rcases a with j | j
    · induction j using Fin.cases with
      | zero => simp
      | succ j => simp [hL j]
    · induction j using Fin.cases with
      | zero => simp [hR0]
      | succ j => simp [hR j]
  apply Submodule.mem_span_singleton.mpr
  exact ⟨v.val (Sum.inl i₀), Subtype.ext heq.symm⟩

/-- The quotient coordinates determine every quotient class. -/
theorem realLeviLowerCoordinates_injective :
    Function.Injective (realLeviLowerCoordinates m) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro x hx
  induction x using Quotient.inductionOn with
  | _ v =>
    change (Submodule.Quotient.mk v :
      (realLinePerp (m + 1) i₀) ⧸ realLineInsidePerp (m + 1) i₀) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    apply realLowerCoordinates_ker_line m v
    exact hx

/-- The coordinate identification of the quotient with the standard
lower-rank vector space. -/
def realLeviLowerEquiv :
    ((realLinePerp (m + 1) i₀) ⧸ realLineInsidePerp (m + 1) i₀) ≃ₗ[ℝ] Vsmall :=
  LinearEquiv.ofBijective (realLeviLowerCoordinates m)
    ⟨realLeviLowerCoordinates_injective m, realLeviLowerCoordinates_surjective m⟩

private theorem J_mulVec_inl (n : ℕ)
    (v : (Fin n ⊕ Fin n) → ℝ) (j : Fin n) :
    (J (Fin n) ℝ *ᵥ v) (Sum.inl j) = -v (Sum.inr j) := by
  simp [J, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]

private theorem J_mulVec_inr (n : ℕ)
    (v : (Fin n ⊕ Fin n) → ℝ) (j : Fin n) :
    (J (Fin n) ℝ *ᵥ v) (Sum.inr j) = v (Sum.inl j) := by
  simp [J, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]

theorem J_pair_sum (n : ℕ)
    (v w : (Fin n ⊕ Fin n) → ℝ) :
    dotProduct v (J (Fin n) ℝ *ᵥ w) =
      (∑ j : Fin n, v (Sum.inr j) * w (Sum.inl j)) -
        (∑ j : Fin n, v (Sum.inl j) * w (Sum.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type, J_mulVec_inl, J_mulVec_inr,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  abel

theorem realLowerVector_symplectic_pair (v w : Vsmall) :
    dotProduct (realLowerVector m v)
      (J (Fin (m + 1)) ℝ *ᵥ realLowerVector m w) =
      dotProduct v (J (Fin m) ℝ *ᵥ w) := by
  rw [J_pair_sum (m + 1), J_pair_sum m]
  simp [Fin.sum_univ_succ, realLowerVector]

theorem realLeviLowerEquiv_apply_mk
    (v : realLinePerp (m + 1) i₀) :
    realLeviLowerEquiv m ⟦v⟧ = realLowerCoordinates m v.val := rfl

theorem realLeviLowerEquiv_symm_apply (v : Vsmall) :
    (realLeviLowerEquiv m).symm v = ⟦realLowerVectorLinear m v⟧ := by
  apply (realLeviLowerEquiv m).injective
  simp only [LinearEquiv.apply_symm_apply, realLeviLowerEquiv_apply_mk]
  change v = realLowerCoordinates m (realLowerVector m v)
  exact (realLowerCoordinates_vector m v).symm

/-- The explicit quotient identification preserves the standard symplectic
form. -/
theorem realLeviLowerEquiv_symplectic
    (x y : (realLinePerp (m + 1) i₀) ⧸ realLineInsidePerp (m + 1) i₀) :
    realLeviQuotientForm (m + 1) i₀ x y =
      dotProduct (realLeviLowerEquiv m x)
        (J (Fin m) ℝ *ᵥ realLeviLowerEquiv m y) := by
  let v := realLeviLowerEquiv m x
  let w := realLeviLowerEquiv m y
  have hx : x = ⟦realLowerVectorLinear m v⟧ := by
    calc
      x = (realLeviLowerEquiv m).symm v := by simp [v]
      _ = _ := realLeviLowerEquiv_symm_apply m v
  have hy : y = ⟦realLowerVectorLinear m w⟧ := by
    calc
      y = (realLeviLowerEquiv m).symm w := by simp [w]
      _ = _ := realLeviLowerEquiv_symm_apply m w
  rw [hx, hy, realLeviQuotientForm_mk]
  change dotProduct (realLowerVector m v)
      (J (Fin (m + 1)) ℝ *ᵥ realLowerVector m w) =
    dotProduct (realLowerCoordinates m (realLowerVector m v))
      (J (Fin m) ℝ *ᵥ realLowerCoordinates m (realLowerVector m w))
  simpa only [realLowerCoordinates_vector] using
    realLowerVector_symplectic_pair m v w

/-- The action of the real-line parabolic in lower-rank coordinates. -/
def realLeviLowerAction (p : realLineParabolic (m + 1) i₀) :
    Module.End ℝ Vsmall :=
  (realLeviLowerEquiv m).toLinearMap.comp
    ((realLeviQuotientAction (m + 1) i₀ p).comp
      (realLeviLowerEquiv m).symm.toLinearMap)

theorem realLeviLowerAction_apply
    (p : realLineParabolic (m + 1) i₀) (v : Vsmall) :
    realLeviLowerAction m p v =
      realLeviLowerEquiv m
        (realLeviQuotientAction (m + 1) i₀ p ((realLeviLowerEquiv m).symm v)) := rfl

/-- The lower-rank action preserves the standard symplectic form. -/
theorem realLeviLowerAction_symplectic
    (p : realLineParabolic (m + 1) i₀) (v w : Vsmall) :
    dotProduct (realLeviLowerAction m p v)
      (J (Fin m) ℝ *ᵥ realLeviLowerAction m p w) =
        dotProduct v (J (Fin m) ℝ *ᵥ w) := by
  rw [realLeviLowerAction_apply, realLeviLowerAction_apply]
  calc
    _ = realLeviQuotientForm (m + 1) i₀
          (realLeviQuotientAction (m + 1) i₀ p ((realLeviLowerEquiv m).symm v))
          (realLeviQuotientAction (m + 1) i₀ p ((realLeviLowerEquiv m).symm w)) :=
        (realLeviLowerEquiv_symplectic m _ _).symm
    _ = realLeviQuotientForm (m + 1) i₀
          ((realLeviLowerEquiv m).symm v) ((realLeviLowerEquiv m).symm w) :=
        realLeviQuotientForm_action (m + 1) i₀ p _ _
    _ = dotProduct v (J (Fin m) ℝ *ᵥ w) := by
      simpa using realLeviLowerEquiv_symplectic m
        ((realLeviLowerEquiv m).symm v) ((realLeviLowerEquiv m).symm w)

/-- The transported action is an element of the actual lower-rank
symplectic group. -/
theorem realLeviLowerAction_matrix_mem
    (p : realLineParabolic (m + 1) i₀) :
    LinearMap.toMatrix' (realLeviLowerAction m p) ∈
      symplecticGroup (Fin m) ℝ := by
  rw [SymplecticGroup.mem_iff']
  apply Matrix.toBilin'.injective
  rw [← Matrix.toBilin'_comp]
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simpa only [Matrix.toBilin'_apply', Matrix.toLin'_toMatrix',
    LinearMap.BilinForm.comp_apply] using
    realLeviLowerAction_symplectic m p v w

theorem realLeviLowerAction_one :
    realLeviLowerAction m 1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [realLeviLowerAction_apply, realLeviQuotientAction_one]
  simp

theorem realLeviLowerAction_mul
    (p q : realLineParabolic (m + 1) i₀) :
    realLeviLowerAction m (p * q) =
      (realLeviLowerAction m p).comp (realLeviLowerAction m q) := by
  apply LinearMap.ext
  intro v
  rw [realLeviLowerAction_apply, realLeviQuotientAction_mul]
  simp [realLeviLowerAction_apply]

/-- The actual homomorphism from the real-line parabolic to the lower-rank
symplectic group, obtained from its action on the perpendicular quotient. -/
def realLeviLowerGroupHom :
    realLineParabolic (m + 1) i₀ →* symplecticGroup (Fin m) ℝ where
  toFun p := ⟨LinearMap.toMatrix' (realLeviLowerAction m p),
    realLeviLowerAction_matrix_mem m p⟩
  map_one' := by
    apply Subtype.ext
    simp [realLeviLowerAction_one]
  map_mul' p q := by
    apply Subtype.ext
    simp [realLeviLowerAction_mul, LinearMap.toMatrix'_comp]

/-- The scalar and lower-rank symplectic actions of the real-line
parabolic form its concrete Levi projection. -/
def realLineLeviProjection :
    realLineParabolic (m + 1) i₀ →*
      ℝˣ × symplecticGroup (Fin m) ℝ where
  toFun p := (realLineCharacter (m + 1) i₀ p, realLeviLowerGroupHom m p)
  map_one' := by simp
  map_mul' p q := by simp

end ClassicalFPP.SplitSymplecticEnd
