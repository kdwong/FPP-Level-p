import ClassicalFPP.SectionEightAreaDual
import ClassicalFPP.SectionEightAreaBlocks

/-! The compact centralizer of the standard real abelian subspace of the
quaternionic orthogonal pair. The calculation takes place in the defining
unitary representation, so it applies to the inverse image in a cover. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 2400

variable {r δ : ℕ}
local notation "I" => Index r δ

/-- The real span of the area tensors is fixed pointwise. -/
def Centralizes (U : Matrix I I ℂ) : Prop :=
  ∀ x : Fin r → ℝ, U * areas δ (fun i ↦ (x i : ℂ)) * Uᵀ = areas δ (fun i ↦ (x i : ℂ))

def axis (i : Fin r) (a : Fin 2) : I := Sum.inl (a,i)

theorem plane_matrix (i : Fin r) :
    areas δ (fun j ↦ (((Pi.single i 1 : Fin r → ℝ) j) : ℂ)) =
      (basic (axis i 0) (axis i 1) : alternating I).val := by
  ext a b
  rcases a with ⟨a,k⟩|a <;> rcases b with ⟨b,l⟩|b <;>
    simp [areas,basic,blockDiagonal_apply,Pi.single_apply,axis,Matrix.single]
  by_cases hki : k = i
  · subst k
    by_cases hli : l = i
    · subst l
      fin_cases a <;> fin_cases b <;> simp [J]
    simp [Ne.symm hli]
  simp [hki,Ne.symm hki]

theorem intertwines {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (h : Centralizes U)
    (i : Fin r) :
    U * (basic (axis i 0) (axis i 1)).val =
      (basic (axis i 0) (axis i 1)).val * Uᴴᵀ := by
  have he := h (Pi.single i 1)
  rw [plane_matrix] at he
  have ht : Uᵀ * Uᴴᵀ = 1 := by rw [← transpose_mul,hu,transpose_one]
  conv_rhs => rw [← he,Matrix.mul_assoc _ Uᵀ,ht,Matrix.mul_one]

/-- The two coordinates of each plane have no matrix entries joining
them to its complement. -/
theorem mixed_zero {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (h : Centralizes U)
    (i : Fin r) (b : I) (hb : ∀ a, b ≠ axis i a) (a : Fin 2) :
    U b (axis i a) = 0 ∧ U (axis i a) b = 0 := by
  have e := intertwines hu h i
  let x := axis (δ := δ) i 0
  let y := axis (δ := δ) i 1
  have hxy : x ≠ y := by simp [x,y,axis]
  change U * (Matrix.single x y 1 - Matrix.single y x 1) =
    (Matrix.single x y 1 - Matrix.single y x 1) * Uᴴᵀ at e
  rw [Matrix.mul_sub,Matrix.sub_mul] at e
  have col (z : I) := congrFun (congrFun e b) z
  have row (z : I) := congrFun (congrFun e z) b
  have hx : b ≠ x := hb 0
  have hy : b ≠ y := hb 1
  have cx := col y
  have cy := col x
  have rx := row y
  have ry := row x
  simp only [Matrix.sub_apply,mul_single_apply_same,
    mul_single_apply_of_ne (1:ℂ) _ _ _ _ hxy,mul_single_apply_of_ne (1:ℂ) _ _ _ _ hxy.symm,
    single_mul_apply_of_ne (1:ℂ) _ _ _ _ hx,single_mul_apply_of_ne (1:ℂ) _ _ _ _ hy,
    mul_one,sub_zero,zero_sub,neg_eq_zero] at cx cy
  simp only [Matrix.sub_apply,mul_single_apply_of_ne (1:ℂ) _ _ _ _ hx,
    mul_single_apply_of_ne (1:ℂ) _ _ _ _ hy,single_mul_apply_same,
    single_mul_apply_of_ne (1:ℂ) _ _ _ _ hxy,single_mul_apply_of_ne (1:ℂ) _ _ _ _ hxy.symm,
    transpose_apply,conjTranspose_apply,one_mul,sub_zero,zero_sub,
    neg_eq_zero,eq_comm (a := (0:ℂ)),star_eq_zero] at rx ry
  fin_cases a
  · exact ⟨cx,rx⟩
  exact ⟨cy,ry⟩

theorem block_form (hδ : δ ≤ 1) {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    (h : Centralizes U) :
    ∃ (A : Fin r → Plane) (z : Fin δ → ℂ), U = blocks A z := by
  refine ⟨fun i a b ↦ U (axis i a) (axis i b),fun j ↦ U (.inr j) (.inr j),?_⟩
  ext a b
  rcases a with ⟨a,k⟩|a <;> rcases b with ⟨b,l⟩|b
  · let A (i : Fin r) : Plane := fun a b ↦ U (axis i a) (axis i b)
    change U (.inl (a,k)) (axis l b) = blockDiagonal A (a,k) (b,l)
    rw [blockDiagonal_apply]
    by_cases hkl : k = l
    · subst l
      rw [if_pos rfl]
      rfl
    rw [if_neg hkl]
    exact (mixed_zero hu h l (.inl (a,k)) (by simp [axis,hkl]) b).1
  · exact (mixed_zero hu h k (.inr b) (by simp [axis]) a).2
  · exact (mixed_zero hu h l (.inr a) (by simp [axis]) b).1
  have e : a = b := Fin.ext (by omega)
  subst b
  simp [blocks]

/-- The full pointwise stabilizer in the defining unitary group is the
product of one special unitary group on each plane and the unitary group
of the possible remaining line. -/
theorem centralizer_iff (hδ : δ ≤ 1) (U : Matrix I I ℂ) :
    (Uᴴ * U = 1 ∧ Centralizes U) ↔
      ∃ (A : Fin r → Plane) (z : Fin δ → ℂ), U = blocks A z ∧
        (∀ i, (A i)ᴴ * A i = 1 ∧ (A i).det = 1) ∧ ∀ j, conj (z j) * z j = 1 := by
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨A,z,rfl⟩ := block_form hδ hu h
    obtain ⟨hA,hz⟩ := (blocks_unitary A z).mp hu
    refine ⟨A,z,rfl,fun i ↦ ⟨hA i,?_⟩,hz⟩
    have he := h (fun _ ↦ 1)
    rw [tensor_transform] at he
    simpa only [Complex.ofReal_one,mul_one] using congrFun (injective r δ he) i
  rintro ⟨A,z,rfl,hA,hz⟩
  refine ⟨(blocks_unitary A z).mpr ⟨fun i ↦ (hA i).1,hz⟩,fun x ↦ ?_⟩
  rw [tensor_transform]
  exact congrArg (areas δ) (funext fun i ↦ by rw [(hA i).2,one_mul])

/-- The assertion on invariant functionals uses only the image of the
compact centralizer. Thus the same statement holds for a surjective
cover of that centralizer. -/
theorem centralizer_dual_iff {K : Type*} (hδ : δ ≤ 1) (ρ : K → Matrix I I ℂ)
    (hρ : ∀ U, U ∈ Set.range ρ ↔ Uᴴ * U = 1 ∧ Centralizes U)
    (f : Module.Dual ℂ (alternating I)) :
    (∀ k X, f (wedge (ρ k) X) = f X) ↔ ∃! y, f = pairing I (areaTensor δ y) := by
  rw [← fixed_dual_iff hδ]
  constructor
  · intro h A z hA hz
    obtain ⟨k,hk⟩ := (hρ _).mpr ((centralizer_iff hδ (blocks A z)).mpr ⟨A,z,rfl,hA,hz⟩)
    rw [← hk]
    exact h k
  intro h k
  obtain ⟨A,z,he,hA,hz⟩ := (centralizer_iff hδ (ρ k)).mp ((hρ _).mp ⟨k,rfl⟩)
  rw [he]
  exact h A z hA hz

end ClassicalFPP.SectionEight.Areas
