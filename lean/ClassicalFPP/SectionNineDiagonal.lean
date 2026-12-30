import ClassicalFPP.SectionNineSpherical

/-! The real diagonal subspace of the traceless self-adjoint matrices. -/
noncomputable section
namespace ClassicalFPP.SectionNine

variable {n : ℕ}

def traceMap (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r x := by simp [Finset.mul_sum]

abbrev Diagonal (n : ℕ) := LinearMap.ker (traceMap n)

/-- Orthogonal projection off the scalar matrices. -/
def project (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] Diagonal n where
  toFun x := ⟨fun i ↦ x i - (∑ j, x j) / (n+1 : ℝ), by
    change (∑ i, (x i - (∑ j, x j) / (n+1 : ℝ))) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib, Submodule.coe_add]
    ring
  map_smul' r x := by
    apply Subtype.ext
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, ← Finset.mul_sum]
    ring

theorem project_faithful (x : Fin (n+1) → ℝ) (h : (∑ i, x i) = 0)
    (he : project n x = 0) : x = 0 := by
  funext i
  have hi := congrFun (congrArg Subtype.val he) i
  simpa [project, h] using hi

/-- Reflection in the simple root of index i. -/
def reflection (i : Fin n) : Module.End ℝ (Diagonal n) where
  toFun x := ⟨x.val ∘ adjacent i, by
    change (∑ j, x.val (adjacent i j)) = 0
    rw [Equiv.sum_comp]
    exact x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflection_sq (i : Fin n) : Function.Involutive (reflection i) := by
  intro x
  apply Subtype.ext
  funext j
  exact congrArg x.val (adjacent_involutive i j)

theorem reflection_project (i : Fin n) (x : Fin (n+1) → ℝ) :
    reflection i (project n x) = project n (x ∘ adjacent i) := by
  apply Subtype.ext
  funext j
  simp only [project, reflection, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    Equiv.sum_comp]

/-- The simple coroot e_i - e_{i+1}. -/
def coroot (i : Fin n) : Diagonal n :=
  ⟨fun j ↦ (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0), by
    change (∑ j : Fin (n+1), ((if j = i.castSucc then (1 : ℝ) else 0) -
      (if j = i.succ then 1 else 0))) = 0
    simp [Finset.sum_sub_distrib]⟩

theorem anti_eq_coroot (i : Fin n) (x : Diagonal n) (h : reflection i x = -x) :
    x = x.val i.castSucc • coroot i := by
  have he (j) : x.val (adjacent i j) = -x.val j := congrFun (congrArg Subtype.val h) j
  apply Subtype.ext
  funext j
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rcases eq_or_ne j i.castSucc with rfl | hj
  · simp [coroot, hne]
  rcases eq_or_ne j i.succ with rfl | hk
  · simpa [coroot, adjacent, hne.symm] using he i.castSucc
  have h₀ := he j
  rw [adjacent, Equiv.swap_apply_of_ne_of_ne hj hk] at h₀
  simp [coroot, hj, hk, show x.val j = 0 by linarith]

end ClassicalFPP.SectionNine
