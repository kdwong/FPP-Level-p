import ClassicalFPP.SectionSixMatrixRho
import ClassicalFPP.SectionSixProjection

/-! The site formula as a projection onto the actual orthogonal root chambers. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionSix

def orthogonalCoordinateNorm {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (v : V) : ℝ := ∑ i, (e.equivFun v i) ^ 2

def IsOrthogonalRootProjection {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (positiveRoots : Finset V) (ν target : V) : Prop :=
  (∀ α ∈ positiveRoots, 0 ≤ orthogonalWeightFunctional e (e.equivFun target) α) ∧
    ∀ η, (∀ α ∈ positiveRoots, 0 ≤ orthogonalWeightFunctional e (e.equivFun η) α) →
      orthogonalCoordinateNorm e (target - ν) ≤ orthogonalCoordinateNorm e (η - ν)

theorem orthogonal_rootProjection_B_of_coordinates
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (a p : Fin n → ℝ)
    (hp : Antitone p) (hp0 : ∀ i, 0 ≤ p i)
    (hmin : ∀ y : Fin n → ℝ, Antitone y → (∀ i, 0 ≤ y i) →
      (∑ i, (p i - a i) ^ 2) ≤ ∑ i, (y i - a i) ^ 2) :
    IsOrthogonalRootProjection e (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e)
      (e.equivFun.symm a) (e.equivFun.symm p) := by
  constructor
  · rw [LinearEquiv.apply_symm_apply]
    exact (orthogonal_short_long_chamber_iff e p).mpr ⟨hp, hp0⟩
  · intro η hη
    obtain ⟨hy, hy0⟩ := (orthogonal_short_long_chamber_iff e (e.equivFun η)).mp hη
    simpa only [orthogonalCoordinateNorm, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply] using
      hmin (e.equivFun η) hy hy0

theorem orthogonal_rootProjection_D_of_coordinates
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (a p : Fin n → ℝ)
    (hp : ∀ i j, i < j → |p j| ≤ p i)
    (hmin : ∀ y : Fin n → ℝ, (∀ i j, i < j → |y j| ≤ y i) →
      (∑ i, (p i - a i) ^ 2) ≤ ∑ i, (y i - a i) ^ 2) :
    IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e)
      (e.equivFun.symm a) (e.equivFun.symm p) := by
  constructor
  · rw [LinearEquiv.apply_symm_apply]
    exact (orthogonal_long_chamber_iff e p).mpr hp
  · intro η hη
    have hy := (orthogonal_long_chamber_iff e (e.equivFun η)).mp hη
    simpa only [orthogonalCoordinateNorm, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply] using
      hmin (e.equivFun η) hy

theorem orthogonalLongRho_coordinates
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (i : Fin n) :
    e.equivFun (orthogonalLongRho e) i = ((n - (i.val + 1) : ℕ) : ℝ) := by
  rw [orthogonalLongRho_eq]
  simp [Basis.equivFun_apply, Finsupp.single_apply, smul_ite]

theorem orthogonalShortLongRho_coordinates
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (i : Fin n) :
    e.equivFun (orthogonalShortLongRho e) i = ((n - (i.val + 1) : ℕ) : ℝ) + 1 / 2 := by
  rw [orthogonalShortLongRho_eq]
  simp [Basis.equivFun_apply, Finsupp.single_apply, smul_ite]

theorem orthogonal_shifted_weight_D
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (b : Fin n → ℝ) :
    e.equivFun.symm b - orthogonalLongRho e =
      e.equivFun.symm (fun i ↦ b i - n + 1 + i.val) := by
  apply e.equivFun.injective
  ext i
  simp only [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, orthogonalLongRho_coordinates]
  rw [Nat.cast_sub (by have := i.isLt; omega : i.val + 1 ≤ n)]
  push_cast
  ring

theorem orthogonal_shifted_weight_B
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (b : Fin n → ℝ) :
    e.equivFun.symm b - orthogonalShortLongRho e =
      e.equivFun.symm (fun i ↦ b i - n + 1 / 2 + i.val) := by
  apply e.equivFun.injective
  ext i
  simp only [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, orthogonalShortLongRho_coordinates]
  rw [Nat.cast_sub (by have := i.isLt; omega : i.val + 1 ≤ n)]
  push_cast
  ring

theorem mixed_content_root_projection
    {p q n ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (_hparity : ε + δ = 1)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (s i)))
    (t : ℝ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin (n + 1)) ℝ V) :
    let b := fun i ↦ Sum.elim (site α ε) (site β δ) (s i)
    let c := fun i ↦ content (sites α β ε δ) (1 / 2 - t) (b i)
    IsOrthogonalRootProjection e (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e)
      (e.equivFun.symm (fun i ↦ (b i : ℝ) + t) - orthogonalShortLongRho e) (e.equivFun.symm c) := by
  intro b c
  let a := fun i : Fin (n + 1) ↦ (b i : ℝ) - n - (1 / 2 - t) + i.val
  obtain ⟨hc, hc0, hP⟩ := content_projection hα hβ (1 / 2 - t) s hs
  have hinput : e.equivFun.symm (fun i ↦ (b i : ℝ) + t) - orthogonalShortLongRho e = e.equivFun.symm a := by
    rw [orthogonal_shifted_weight_B]
    congr 1
    ext i
    dsimp [a]
    push_cast
    ring
  rw [hinput]
  apply orthogonal_rootProjection_B_of_coordinates e a c hc hc0
  intro y hy hy0
  have h := hP y hy hy0
  have hn : 0 ≤ ∑ i, (y i - c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

theorem evenEven_content_root_projection
    {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α 0) (site β 0) (s i)))
    (t : ℝ) (ht : 0 ≤ t)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin (n + 1)) ℝ V) :
    let b := fun i ↦ Sum.elim (site α 0) (site β 0) (s i)
    let c := fun i ↦ content (sites α β 0 0) (-t) (b i)
    IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e)
      (e.equivFun.symm (fun i ↦ (b i : ℝ) + t) - orthogonalLongRho e) (e.equivFun.symm c) := by
  intro b c
  let a := fun i : Fin (n + 1) ↦ (b i : ℝ) - n - (-t) + i.val
  obtain ⟨hc, hc0, hP⟩ := content_projection hα hβ (-t) s hs
  have hinput : e.equivFun.symm (fun i ↦ (b i : ℝ) + t) - orthogonalLongRho e = e.equivFun.symm a := by
    rw [orthogonal_shifted_weight_D]
    congr 1
    ext i
    dsimp [a]
    push_cast
    ring
  rw [hinput]
  apply orthogonal_rootProjection_D_of_coordinates
  · intro i j hij
    rw [abs_of_nonneg (hc0 j)]
    exact hc hij.le
  · intro y hy
    obtain ⟨hyanti, hyend⟩ := orthogonal_long_chamber_typeD_iff y |>.mp hy
    have ha : 0 ≤ a (Fin.last n) := by
      have hb := Nat.cast_nonneg (α := ℝ) (b (Fin.last n))
      change 0 ≤ (b (Fin.last n) : ℝ) - n - (-t) + n
      linarith
    apply typeD_projection a c ha _ y hyanti hyend
    intro z hz hz0
    have h := hP z hz hz0
    have hn : 0 ≤ ∑ i, (z i - c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

theorem orthogonal_compact_shift_D
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (α : Weight n) :
    e.equivFun.symm (fun i ↦ (α i : ℝ)) + (2 : ℝ) • orthogonalLongRho e =
      e.equivFun.symm (fun i ↦ (site α 0 i : ℝ)) := by
  apply e.equivFun.injective
  ext i
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
    orthogonalLongRho_coordinates]
  simp only [site, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero]
  ring

theorem orthogonal_compact_shift_B
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (α : Weight n) :
    e.equivFun.symm (fun i ↦ (α i : ℝ)) + (2 : ℝ) • orthogonalShortLongRho e =
      e.equivFun.symm (fun i ↦ (site α 1 i : ℝ)) := by
  apply e.equivFun.injective
  ext i
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
    orthogonalShortLongRho_coordinates]
  simp only [site, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem oddOdd_content_root_projection
    {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α 1) (site β 1) (s i)))
    (t : ℝ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin (n + 2)) ℝ V) :
    let b := fun i ↦ Sum.elim (site α 1) (site β 1) (s i)
    let c := fun i ↦ content (sites α β 1 1) (1 - t) (b i)
    let B := Fin.snoc (fun i ↦ (b i : ℝ) + t) 0
    let C := Fin.snoc c 0
    IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e)
      (e.equivFun.symm B - orthogonalLongRho e) (e.equivFun.symm C) := by
  intro b c B C
  let a := fun i : Fin (n + 1) ↦ (b i : ℝ) - n - (1 - t) + i.val
  obtain ⟨hc, hc0, hP⟩ := content_projection hα hβ (1 - t) s hs
  have hm : ∀ y : Fin (n + 1) → ℝ, Antitone y → (∀ i, 0 ≤ y i) →
      (∑ i, (c i - a i) ^ 2) ≤ ∑ i, (y i - a i) ^ 2 := by
    intro y hy hy0
    have h := hP y hy hy0
    have hn : 0 ≤ ∑ i, (y i - c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  obtain ⟨hC, hC0, hD⟩ := typeD_with_zero_projection a c hc hc0 hm
  have hinput : e.equivFun.symm B - orthogonalLongRho e = e.equivFun.symm (Fin.snoc a 0) := by
    rw [orthogonal_shifted_weight_D]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [B, Fin.val_last] <;> ring
    · simp only [B, Fin.snoc_castSucc, Fin.val_castSucc]
      dsimp [a]
      push_cast
      ring
  rw [hinput]
  apply orthogonal_rootProjection_D_of_coordinates
  · intro i j hij
    rw [abs_of_nonneg (hC0 j)]
    exact hC hij.le
  · intro y hy
    obtain ⟨hyanti, hyend⟩ := orthogonal_long_chamber_typeD_iff y |>.mp hy
    exact hD y hyanti hyend

end ClassicalFPP.SectionSix
