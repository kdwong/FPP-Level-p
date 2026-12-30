import ClassicalFPP.SectionEightAreaCoordinates
import ClassicalFPP.SectionEightSplitHeights

/-! Number the coordinates of each two-dimensional plane consecutively. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 2400

variable {n r δ : ℕ} (hd : n = 2*r + δ)

private def number : Index r δ → Fin n
  | .inl (a,j) => ⟨2*j.val + a.val,by omega⟩
  | .inr i => ⟨2*r + i.val,by omega⟩

/-- The two coordinates of plane $j$ have numbers $2j$ and $2j+1$,
starting at zero. The unused coordinates come last. -/
def numbering (hd : n = 2*r + δ) : Index r δ ≃ Fin n := by
  refine Equiv.ofBijective (number hd) ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Index,hd]⟩
  rintro (⟨a,j⟩|i) (⟨b,k⟩|l) h
  · have he := congrArg Fin.val h
    change 2*j.val + a.val = 2*k.val + b.val at he
    have hab : a = b := Fin.ext (by omega)
    have hjk : j = k := Fin.ext (by omega)
    rw [hab,hjk]
  · have he := congrArg Fin.val h
    change 2*j.val + a.val = 2*r + l.val at he
    omega
  · have he := congrArg Fin.val h
    change 2*r + i.val = 2*k.val + b.val at he
    omega
  have he := congrArg Fin.val h
  change 2*r + i.val = 2*r + l.val at he
  exact congrArg Sum.inr (Fin.ext (by omega))

theorem numbering_first (j : Fin r) :
    numbering hd (axis j 0) = planeFirst hd j := rfl

theorem numbering_second (j : Fin r) :
    numbering hd (axis j 1) = planeSecond hd j := rfl

section
variable {ι κ : Type} (e : ι ≃ κ)

/-- Change of labels on the coordinates of an alternating tensor. -/
def relabel : alternating ι ≃ₗ[ℂ] alternating κ where
  toFun X := ⟨reindex e e X.val,by
    change (reindex e e X.val)ᵀ = -reindex e e X.val
    rw [transpose_reindex,show X.valᵀ = -X.val from X.property]
    rfl⟩
  invFun Y := ⟨reindex e.symm e.symm Y.val,by
    change (reindex e.symm e.symm Y.val)ᵀ = -reindex e.symm e.symm Y.val
    rw [transpose_reindex,show Y.valᵀ = -Y.val from Y.property]
    rfl⟩
  left_inv X := Subtype.ext ((reindex e e).symm_apply_apply X.val)
  right_inv Y := Subtype.ext ((reindex e e).apply_symm_apply Y.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_basic [DecidableEq ι] [DecidableEq κ] (i j : ι) :
    relabel e (basic i j) = basic (e i) (e j) := by
  apply Subtype.ext
  change reindex e e (Matrix.single i j (1:ℂ) - Matrix.single j i 1) =
    Matrix.single (e i) (e j) 1 - Matrix.single (e j) (e i) 1
  exact congrArg₂ (· - ·) (submatrix_single_equiv e.symm e.symm i j (1:ℂ))
    (submatrix_single_equiv e.symm e.symm j i (1:ℂ))

end
end ClassicalFPP.SectionEight.Areas
