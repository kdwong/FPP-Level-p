import ClassicalFPP.MatrixParabolic

/-! Reality and semisimplicity of the grading in a faithful matrix representation. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ClassicalFPP.MatrixResolution
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
  {R : MatrixResolution ι J} {d : ι → ℝ}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {H : g}

theorem Grading.span (h : R.Grading (L H) d) (hl : Function.Injective L) :
    (⨆ z : ℂ, (ad ℂ g H).eigenspace z) = ⊤ := by
  apply top_unique
  rw [← h.real_span hl]
  exact iSup_le fun t ↦ le_iSup (fun z : ℂ ↦ (ad ℂ g H).eigenspace z) (t : ℂ)

/-- Every eigenvalue is a difference of two block heights. -/
theorem Grading.eigenvalue (h : R.Grading (L H) d) (hl : Function.Injective L)
    (z : ℂ) (X : g) (hx : X ≠ 0) (he : ⁅H,X⁆ = z • X) :
    ∃ i j, z = ((d i - d j : ℝ) : ℂ) := by
  by_contra! ho
  apply hx
  apply hl
  rw [map_zero]
  apply R.ext_block
  intro i j
  rw [map_zero]
  have hb := h.bracket i j (L X)
  rw [← L.map_lie,he,map_smul,map_smul] at hb
  exact (smul_eq_zero.mp (show (z - ((d i - d j : ℝ) : ℂ)) • R.block i j (L X) = 0 by
    rw [sub_smul,hb,sub_self])).resolve_left (sub_ne_zero.mpr (ho i j))

theorem Grading.real (h : R.Grading (L H) d) (hl : Function.Injective L)
    (z : ℂ) (X : g) (hx : X ≠ 0) (he : ⁅H,X⁆ = z • X) : z.im = 0 := by
  obtain ⟨i,j,rfl⟩ := h.eigenvalue hl z X hx he
  exact Complex.ofReal_im _

theorem Grading.centralizes_iff (h : R.Grading (L H) d) (hl : Function.Injective L)
    (hd : Function.Injective d) (X : g) :
    ⁅H,X⁆ = 0 ↔ ∀ i j, i ≠ j → R.block i j (L X) = 0 := by
  constructor
  · intro he i j hij
    apply h.eigen_block (c := 0)
    · rw [← L.map_lie,he,map_zero,Complex.ofReal_zero,zero_smul]
    exact sub_ne_zero.mpr (fun e ↦ hij (hd e))
  · intro he
    apply hl
    rw [L.map_lie,map_zero]
    apply R.ext_block
    intro i j
    rw [h.bracket,map_zero]
    by_cases hij : i = j
    · rw [hij,sub_self,Complex.ofReal_zero,zero_smul]
    rw [he i j hij,smul_zero]

end ClassicalFPP.MatrixResolution
