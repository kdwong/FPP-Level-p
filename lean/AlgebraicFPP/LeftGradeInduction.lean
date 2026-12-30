import AlgebraicFPP.LeftOppositePieces

/-! Bounded evaluation on each eigenspace of the parabolic grading. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Pointwise TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "R" => Q.oppositeGenerators
local notation "E" => Q.oppositeProducts

private theorem mul_oppositeGenerators (n : ℕ) : E n * R ≤ E (n + 1) := by
  induction n with
  | zero => simp [oppositeProducts]
  | succ n ih =>
    have h : R ≤ E (n + 1) := le_sup_left
    change (R ⊔ R * E n) * R ≤ R ⊔ R * E (n + 1)
    rw [Submodule.sup_mul, mul_assoc]
    exact sup_le ((mul_le_mul' le_rfl h).trans le_sup_right)
      ((mul_le_mul' le_rfl ih).trans le_sup_right)

private theorem exists_decrease_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, Q.gradingAction.HasEigenvalue z → z.re < 0 → δ ≤ -z.re := by
  classical
  let F : Set ℂ := {z | Q.gradingAction.HasEigenvalue z ∧ z.re < 0}
  have hF : F.Finite := Q.gradingAction.finite_hasEigenvalue.subset (fun _ hz ↦ hz.1)
  let S := insert (1 : ℝ) (hF.toFinset.image fun z ↦ -z.re)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · have h := Finset.mem_insert.mp (S.min'_mem hS)
    rcases h with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨z, hz, rfl'⟩ := Finset.mem_image.mp h
      exact rfl' ▸ neg_pos.mpr (hF.mem_toFinset.mp hz).2
  · intro z hz hneg
    exact S.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z, hF.mem_toFinset.mpr ⟨hz, hneg⟩, rfl⟩))


variable {M V : Type v} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (ε : M →ₗ[ℂ] V)
local notation "A" => ρ (Q.grading : 𝔤)
local notation "D" => UniversalEnvelopingAlgebra.lift ℂ ρ

private theorem lower_grade (s : ℂ) (δ : ℝ)
    (hd : ∀ r : ℂ, Q.gradingAction.HasEigenvalue r → r.re < 0 → δ ≤ -r.re)
    (n : ℕ) (z : ℂ) (v : M) (hv : A v = z • v)
    (h : z.re - s.re ≤ ((n : ℝ) + 1) * δ)
    (W : Submodule ℂ M)
    (hl : ∀ (c : ℂ) (x : Q.oppositeRadical), A (ρ (x : 𝔤) v) = c • ρ (x : 𝔤) v →
      c.re - s.re ≤ (n : ℝ) * δ → ρ (x : 𝔤) v ∈ W) :
    ∀ x : Q.oppositeRadical, ρ (x : 𝔤) v ∈ W := by
  intro x
  have hx : (x : 𝔤) ∈ Q.gradingPart {r | r.re < 0} := Q.oppositeRadical_eq_gradingPart ▸ x.property
  suffices hall : ∀ y : 𝔤, y ∈ Q.gradingPart {r | r.re < 0} → ρ y v ∈ W from hall _ hx
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact W.add_mem hx hy
  | mem r y hy =>
    by_cases hy₀ : y = 0
    · simp [hy₀]
    have hr : r ∈ {r : ℂ | r.re < 0} := by
      by_contra hn
      exact hy₀ (by simpa only [iSup_neg hn, Submodule.mem_bot] using hy)
    have hm : y ∈ Q.gradingAction.eigenspace r := by simpa only [iSup_pos hr] using hy
    have hμ : Q.gradingAction.HasEigenvalue r :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hm, hy₀⟩
    have hbr : ⁅(Q.grading : 𝔤), y⁆ = r • y := Module.End.mem_eigenspace_iff.mp hm
    have hrad : y ∈ Q.oppositeRadical := by
      change y ∈ Q.oppositeRadical.toSubmodule
      rw [Q.oppositeRadical_eq_gradingPart]
      exact Submodule.mem_iSup_of_mem r hy
    apply hl (z + r) ⟨y, hrad⟩
    · have k := LinearMap.congr_fun (ρ.map_lie (Q.grading : 𝔤) y) v
      rw [hbr, map_smul, LinearMap.smul_apply, Ring.lie_def, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply, hv, map_smul] at k
      exact (sub_eq_iff_eq_add.mp k.symm).trans (by rw [add_smul, add_comm])
    · have hd' := hd r hμ hr
      rw [Complex.add_re]
      rw [add_mul, one_mul] at h
      linarith

/-- On each bounded set of grades, evaluation on a bounded number of
opposite nilradical factors separates vectors. Consequently a submodule
containing the lowest grade is the whole space if a primitive class in
any higher grade vanishes whenever such evaluations separate vectors. -/
theorem eq_top_of_graded_evaluation (s : ℂ) (W : Submodule ℂ M)
    (hspan : (⨆ z : ℂ, (A).eigenspace z) = ⊤)
    (hsmall : ∀ (z : ℂ) (v : M), A v = z • v → z.re ≤ s.re →
      v ∈ W ∧ (ε v = 0 → v = 0))
    (hsep : ∀ v : M, ε v = 0 → (∀ x : Q.oppositeRadical, ρ (x : 𝔤) v = 0) → v = 0)
    (hprim : ∀ (n : ℕ) (z : ℂ), s.re < z.re →
      (∀ w : M, A w = z • w → ε w = 0 → (∀ y : E n, ε (D (y : U) w) = 0) → w = 0) →
      ∀ v : M, A v = z • v → (∀ x : Q.oppositeRadical, ρ (x : 𝔤) v ∈ W) → v ∈ W) : W = ⊤ := by
  obtain ⟨δ, hδ, hd⟩ := Q.exists_decrease_bound
  have aux (n : ℕ) : ∀ (z : ℂ) (v : M), A v = z • v → z.re - s.re ≤ (n : ℝ) * δ →
      v ∈ W ∧ (ε v = 0 → (∀ y : E n, ε (D (y : U) v) = 0) → v = 0) := by
    induction n with
    | zero =>
      intro z v hv h
      simp only [Nat.cast_zero, zero_mul, sub_nonpos] at h
      exact ⟨(hsmall z v hv h).1, fun he _ ↦ (hsmall z v hv h).2 he⟩
    | succ n ih =>
      intro z v hv h
      rw [Nat.cast_succ] at h
      have separate (w : M) (hw : A w = z • w) (hε : ε w = 0)
          (he : ∀ y : E (n + 1), ε (D (y : U) w) = 0) : w = 0 := by
        apply hsep w hε
        apply Q.lower_grade ρ s δ hd n z w hw h (⊥ : Submodule ℂ M)
        intro c x hx hb
        apply (ih c _ hx hb).2
        · have he' := he ⟨ι (x : 𝔤), Submodule.mem_sup_left ⟨x, rfl⟩⟩
          change ε (D (ι (x : 𝔤)) w) = 0 at he'
          rwa [UniversalEnvelopingAlgebra.lift_ι_apply] at he'
        · intro y
          have hy : (y : U) * ι (x : 𝔤) ∈ E (n + 1) :=
            Q.mul_oppositeGenerators n (Submodule.mul_mem_mul y.property ⟨x, rfl⟩)
          have he' := he ⟨_, hy⟩
          change ε (D ((y : U) * ι (x : 𝔤)) w) = 0 at he'
          rwa [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at he'
      refine ⟨?_, separate v hv⟩
      rcases le_or_gt z.re s.re with hz | hz
      · exact (hsmall z v hv hz).1
      · apply hprim (n + 1) z hz separate v hv
        exact Q.lower_grade ρ s δ hd n z v hv h W (fun c x hx hb ↦ (ih c _ hx hb).1)
  apply top_unique
  rw [← hspan]
  refine iSup_le fun z v hv ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((z.re - s.re) / δ)
  exact (aux n z v (Module.End.mem_eigenspace_iff.mp hv) ((div_lt_iff₀ hδ).mp hn).le).1

end ClassicalFPP.ProperThetaStableParabolic
