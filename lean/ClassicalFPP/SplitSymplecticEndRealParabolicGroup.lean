import ClassicalFPP.SplitSymplecticEndNativeLine
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-! The real symplectic line parabolic and its compact intersection. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

variable (n : ℕ) (i : Fin n)
local notation "Sp" => Matrix.symplecticGroup (Fin n) ℝ
local notation "V" => (Fin n ⊕ Fin n) → ℝ
local notation "e₀" => (Pi.single (Sum.inl i) (1 : ℝ) : V)

/-- The real line spanned by an active isotropic coordinate vector. -/
def realLineSet : Set V := Set.range (fun a : ℝ ↦ a • e₀)

/-- The stabilizer of the active real isotropic line in the original real
symplectic group. -/
def realLineParabolic : Subgroup Sp :=
  MulAction.stabilizer Sp (realLineSet n i)

theorem mem_realLineParabolic_imp (g : Sp) (hg : g ∈ realLineParabolic n i) :
    ∃ a : ℝ, g.val *ᵥ e₀ = a • e₀ := by
  have he : e₀ ∈ realLineSet n i := ⟨1, by simp [realLineSet]⟩
  have hs : g • realLineSet n i = realLineSet n i :=
    MulAction.mem_stabilizer_iff.mp hg
  have hge : g • e₀ ∈ realLineSet n i := by
    rw [← hs]
    exact Set.smul_mem_smul_set he
  obtain ⟨a, ha⟩ := hge
  exact ⟨a, ha.symm⟩

theorem mem_realLineParabolic_of (g : Sp) (a : ℝ)
    (ha : g.val *ᵥ e₀ = a • e₀) : g ∈ realLineParabolic n i := by
  change g • e₀ = a • e₀ at ha
  have he0 : e₀ ≠ (0 : V) := by
    intro hz
    have hz0 := congrFun hz (Sum.inl i)
    simpa using hz0
  have ha0 : a ≠ 0 := by
    intro hz
    have hzero : g • e₀ = (0 : V) := by simpa [hz] using ha
    have hback := congrArg (fun v : V ↦ g⁻¹ • v) hzero
    exact he0 (by simpa using hback)
  apply MulAction.mem_stabilizer_iff.mpr
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
    obtain ⟨b, rfl⟩ := hw
    refine ⟨b * a, ?_⟩
    change (b * a) • e₀ = g • (b • e₀)
    rw [smul_comm, ha, smul_smul]
  · rintro ⟨b, rfl⟩
    apply Set.mem_smul_set.mpr
    refine ⟨(b * a⁻¹) • e₀, ⟨b * a⁻¹, rfl⟩, ?_⟩
    change g • ((b * a⁻¹) • e₀) = b • e₀
    rw [smul_comm, ha, smul_smul]
    field_simp

theorem mem_realLineParabolic_iff (g : Sp) :
    g ∈ realLineParabolic n i ↔
      ∃ a : ℝ, g.val *ᵥ e₀ = a • e₀ :=
  ⟨fun hg ↦ mem_realLineParabolic_imp n i g hg,
    fun ⟨a, ha⟩ ↦ mem_realLineParabolic_of n i g a ha⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The compact line-stabilizer product is exactly the intersection of the
original real symplectic parabolic with the original compact subgroup. -/
theorem actual_compact_parabolic_intersection :
    Set.range (endActualCompactIntersectionInclusion (J := J)) =
      {k : symplecticOrthogonalSubgroup (Fin (Fintype.card (Unit ⊕ J))) |
        k.val ∈ realLineParabolic (Fintype.card (Unit ⊕ J))
          ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))} := by
  rw [actual_compact_intersection_native_range]
  ext k
  exact (mem_realLineParabolic_iff
    (Fintype.card (Unit ⊕ J))
    ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ())) k.val).symm

end ClassicalFPP.SplitSymplecticEnd
