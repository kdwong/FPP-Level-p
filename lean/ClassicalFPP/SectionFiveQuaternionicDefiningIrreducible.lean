import ClassicalFPP.SectionFiveQuaternionicComplexType
import ClassicalFPP.SectionFiveQuaternionicFiberIrreducible

/-! Irreducibility of the complex defining quaternionic representation. -/

noncomputable section
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "W" => PiLp 2 (fun _ : Fin d ↦ ℍ)

def endQuaternionDiagonal (u : Fin d → unitary ℍ) : endQuaternionUnitaryGroup d :=
  ⟨endQuaternionTuple.trans
    ((LinearIsometryEquiv.piLpCongrRight 2 (fun i ↦ Unitary.mulLeft ℝ ℍ (u i))).trans
      endQuaternionTuple.symm), by
    intro q z
    apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    simp [endQuaternionScalarRight, mul_assoc]⟩

@[simp] theorem endQuaternionDiagonal_apply (u : Fin d → unitary ℍ) (v : W) (i : Fin d) :
    endQuaternionComplexDefiningRepresentation (endQuaternionDiagonal u, 1) v i =
      (u i : ℍ) * v i := by
  simp [endQuaternionComplexDefiningRepresentation, endQuaternionComplexDefiningAction,
    endQuaternionDiagonal]

def endQuaternionPermutation (e : Equiv.Perm (Fin d)) : endQuaternionUnitaryGroup d :=
  ⟨endQuaternionTuple.trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℍ e).trans
    endQuaternionTuple.symm), by
    intro q z
    apply endQuaternionTuple.injective
    apply PiLp.ext
    intro i
    simp [endQuaternionScalarRight, Equiv.piCongrLeft']⟩

theorem endQuaternionPermutation_single (e : Equiv.Perm (Fin d)) (i : Fin d) (w : ℍ) :
    endQuaternionComplexDefiningRepresentation (endQuaternionPermutation e, 1)
      (PiLp.single 2 i w) = PiLp.single 2 (e i) w := by
  simp [endQuaternionComplexDefiningRepresentation, endQuaternionComplexDefiningAction,
    endQuaternionPermutation]

theorem endQuaternionDiagonal_single (u : unitary ℍ) (i : Fin d) (w : ℍ) :
    endQuaternionComplexDefiningRepresentation (endQuaternionDiagonal (fun _ ↦ u), 1)
      (PiLp.single 2 i w) = PiLp.single 2 i ((u : ℍ) * w) := by
  apply PiLp.ext
  intro j
  by_cases h : j = i <;> simp [h]

theorem endQuaternionCoordinate_mem
    (M : Subrepresentation (endQuaternionComplexDefiningRepresentation (d := d)))
    {v : W} (hv : v ∈ M) (i : Fin d) : PiLp.single 2 i (v i) ∈ M := by
  let u : Fin d → unitary ℍ := fun j ↦ if j = i then -1 else 1
  have h := M.toSubmodule.restrictScalars ℝ |>.smul_mem (1 / 2 : ℝ)
    (M.toSubmodule.sub_mem hv (M.apply_mem_toSubmodule (endQuaternionDiagonal u, 1) hv))
  have he : (1 / 2 : ℝ) • (v - endQuaternionComplexDefiningRepresentation
      (endQuaternionDiagonal u, 1) v) = PiLp.single 2 i (v i) := by
    have hc (a : ℍ) : (1 / 2 : ℝ) • (a - -a) = a := by
      rw [sub_neg_eq_add, ← two_smul ℝ a, smul_smul]
      norm_num
    apply PiLp.ext
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [PiLp.smul_apply, PiLp.sub_apply, endQuaternionDiagonal_apply, u,
        if_pos rfl, ite_true, Unitary.coe_neg, Submonoid.coe_one, neg_one_mul,
        PiLp.single_eq_same]
        using hc (v i)
    · simp [u, hji]
  rwa [he] at h

theorem endQuaternionDefining_subrepresentation
    (M : Subrepresentation (endQuaternionComplexDefiningRepresentation (d := d))) :
    M = ⊥ ∨ M = ⊤ := by
  by_cases hM : M = ⊥
  · exact Or.inl hM
  · right
    have hM' : M.toSubmodule ≠ ⊥ := fun h ↦ hM (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM'
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by
      by_contra! h
      exact hv0 (PiLp.ext h)
    let f : ℍ →ₗ[ℝ] W := ((WithLp.linearEquiv 2 ℝ (Fin d → ℍ)).symm.toLinearMap).comp
      (LinearMap.single ℝ (fun _ : Fin d ↦ ℍ) i)
    let N := (M.toSubmodule.restrictScalars ℝ).comap f
    have hN : N ≠ ⊥ := by
      intro h
      have hvN : v i ∈ N := endQuaternionCoordinate_mem M hv i
      rw [h] at hvN
      exact hi hvN
    have htop : N = ⊤ := (endQuaternion_invariant_submodule N (fun u w hw ↦ by
      change PiLp.single 2 i ((u : ℍ) * w) ∈ M
      rw [← endQuaternionDiagonal_single]
      exact M.apply_mem_toSubmodule _ hw)).resolve_left hN
    have hs (j : Fin d) (w : ℍ) : PiLp.single 2 j w ∈ M := by
      have hw : PiLp.single 2 i w ∈ M := by
        change w ∈ N
        rw [htop]
        trivial
      have hp := M.apply_mem_toSubmodule
        (endQuaternionPermutation (Equiv.swap i j), 1) hw
      simpa only [endQuaternionPermutation_single, Equiv.swap_apply_left] using! hp
    apply top_unique
    intro w _
    have he : ∑ j : Fin d, PiLp.single 2 j (w j) = w := by
      apply PiLp.ext
      intro j
      simp
    rw [← he]
    exact M.toSubmodule.sum_mem (fun j _ ↦ hs j (w j))

theorem endQuaternionComplexDefining_irreducible [NeZero d] :
    Representation.IsIrreducible (endQuaternionComplexDefiningRepresentation (d := d)) := by
  let ρ := endQuaternionComplexDefiningRepresentation (d := d)
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have h1 : (PiLp.single 2 (0 : Fin d) (1 : ℍ) : W) ∈ (⊥ : Subrepresentation ρ) :=
      h.symm ▸ (show (PiLp.single 2 (0 : Fin d) (1 : ℍ) : W) ∈
        (⊤ : Subrepresentation ρ) from trivial)
    exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin d)).mp h1)
  let : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbt⟩⟩
  exact ⟨endQuaternionDefining_subrepresentation⟩

theorem endQuaternionComplexType_irreducible [NeZero d] :
    Representation.IsIrreducible (endQuaternionComplexType (d := d)).toRepresentation :=
  irreducible_of_equiv endQuaternionComplexTypeEquiv (endQuaternionComplexDefining_irreducible (d := d))

end ClassicalFPP.SectionFive
