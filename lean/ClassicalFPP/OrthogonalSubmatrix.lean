import ClassicalFPP.PairedMatrixSupport

/-! Restriction and extension by zero for paired isotropic indices. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I]
  {o : J → J} {p : I → I} {j : I → J}
  (ho : Function.Involutive o) (hp : Function.Involutive p)
  (hj : Function.Injective j) (hjp : ∀ i, j (p i) = o (j i))
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)
local notation "L₁" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix p)

include hj in
theorem supported_submatrix_mul {X : Matrix J J ℂ} (h : Supported (Set.range j) X)
    (Y : Matrix J J ℂ) :
    (X*Y).submatrix j j = X.submatrix j j * Y.submatrix j j := by
  ext a b
  simp only [submatrix_apply,Matrix.mul_apply]
  calc
    _ = ∑ k ∈ Finset.univ.image j, X (j a) k * Y k (j b) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hz : X (j a) k = 0 := by
        by_contra hne
        obtain ⟨u,rfl⟩ := (h _ _ hne).2
        exact hk (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
      rw [hz,zero_mul]
    _ = _ := Finset.sum_image (f := fun k ↦ X (j a) k * Y k (j b)) hj.injOn

include ho hp hjp in
theorem submatrix_skew (X : L₀) : X.val.submatrix j j ∈ L₁ := by
  apply (mem_orthogonalPairingLieAlgebra_iff p hp _).mpr
  intro a b
  rw [submatrix_apply,hjp,hjp,submatrix_apply]
  exact (mem_orthogonalPairingLieAlgebra_iff o ho _).mp X.property _ _

include ho hp hj hjp in
theorem supported_preimage [Nonempty I] (X : L₁) :
    ∃ Y : L₀, Supported (Set.range j) Y.val ∧ Y.val.submatrix j j = X.val := by
  let r := Function.invFun j
  have hr : Function.LeftInverse r j := Function.leftInverse_invFun hj
  let Y : Matrix J J ℂ := fun a b ↦
    if a ∈ Set.range j ∧ b ∈ Set.range j then X.val (r a) (r b) else 0
  have he (a b : I) : Y (j a) (j b) = X.val a b := by
    unfold Y
    rw [if_pos ⟨Set.mem_range_self a,Set.mem_range_self b⟩,hr a,hr b]
  have hs : Supported (Set.range j) Y := by
    intro a b hab
    by_contra h
    exact hab (if_neg h)
  have hm (a : J) : o a ∈ Set.range j ↔ a ∈ Set.range j := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨p i,by rw [hjp,hi,ho a]⟩
    rintro ⟨i,rfl⟩
    exact ⟨p i,hjp i⟩
  refine ⟨⟨Y,?_⟩,hs,?_⟩
  · apply (mem_orthogonalPairingLieAlgebra_iff o ho _).mpr
    intro a b
    by_cases h : a ∈ Set.range j ∧ b ∈ Set.range j
    · obtain ⟨⟨i,rfl⟩,⟨k,rfl⟩⟩ := h
      rw [← hjp,← hjp,he,he]
      exact (mem_orthogonalPairingLieAlgebra_iff p hp _).mp X.property _ _
    have h' : ¬(o b ∈ Set.range j ∧ o a ∈ Set.range j) := by
      rw [hm,hm,and_comm]
      exact h
    rw [not_ne_iff.mp (mt (hs _ _) h'),not_ne_iff.mp (mt (hs _ _) h),neg_zero]
  ext a b
  exact he a b

end ClassicalFPP.CompactFactor
