import SharedGK.Modules.Basic
import AlgebraicFPP.SpinCliffordBracket
import AlgebraicFPP.SpinRowChange

/-! The two compact Lie actions given by the oriented real frames. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)

variable {g J : Type} [LieRing g] [LieAlgebra ℂ g]
  [DecidableEq J] [Fintype J] {b : J → Bool}
  (ρ : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (hs : ∀ x, (ρ x).transpose = -(ρ x))
  (hb : ∀ x, PreservesRows b (ρ x))
  (u : Fin n → J) (hu : ∃ z, FullRow b z u)

def frameLieAction (ε : ℂ) : g →ₗ⁅ℂ⁆ End ℂ (spinRow F ε) where
  toFun x := rowMatrixGenerator F ε ((ρ x).submatrix u u)
  map_add' x y := by
    rw [map_add]
    exact map_add (rowMatrixGenerator F ε) ((ρ x).submatrix u u) ((ρ y).submatrix u u)
  map_smul' t x := by
    rw [map_smul]
    exact map_smul (rowMatrixGenerator F ε) t ((ρ x).submatrix u u)
  map_lie' {x y} := by
    obtain ⟨z,h⟩ := hu
    have hsk : ((ρ x).submatrix u u).transpose = -(ρ x).submatrix u u := by
      change ((ρ x).transpose).submatrix u u = _
      rw [hs]
      rfl
    have he : (ρ ⁅x,y⁆).submatrix u u =
        ⁅(ρ x).submatrix u u,(ρ y).submatrix u u⁆ := by
      rw [ρ.map_lie,Ring.lie_def,Ring.lie_def,h.product h u (ρ y) (hb x),
        h.product h u (ρ x) (hb y)]
      rfl
    rw [he,rowMatrixGenerator_lie F ε hsk]

variable {L R : Type} (f : RealFrame L R n c)
open RealFrame

theorem RealFrame.large_full :
    ∃ z, FullRow RealFrame.side z (fun i : Fin n ↦ f.axis (.inl i)) := by
  cases f with
  | first u v =>
    refine ⟨true,fun i j h ↦ u.injective (Sum.inl.inj h),fun _ ↦ rfl,?_⟩
    rintro (i | j) h
    · exact ⟨u.symm i,congrArg Sum.inl (u.apply_symm_apply i)⟩
    · cases h
  | second u v =>
    refine ⟨false,fun i j h ↦ u.injective (Sum.inr.inj h),fun _ ↦ rfl,?_⟩
    rintro (i | j) h
    · cases h
    · exact ⟨u.symm j,congrArg Sum.inr (u.apply_symm_apply j)⟩

theorem RealFrame.small_full :
    ∃ z, FullRow RealFrame.side z (fun i : Fin c ↦ f.axis (.inr i)) := by
  cases f with
  | first u v =>
    refine ⟨false,fun i j h ↦ v.injective (Sum.inr.inj h),fun _ ↦ rfl,?_⟩
    rintro (i | j) h
    · cases h
    · exact ⟨v.symm j,congrArg Sum.inr (v.apply_symm_apply j)⟩
  | second u v =>
    refine ⟨true,fun i j h ↦ v.injective (Sum.inl.inj h),fun _ ↦ rfl,?_⟩
    rintro (i | j) h
    · exact ⟨v.symm i,congrArg Sum.inl (v.apply_symm_apply i)⟩
    · cases h

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  (π : g →ₗ⁅ℂ⁆ Matrix (L ⊕ R) (L ⊕ R) ℂ)
  (hπ : ∀ x, (π x).transpose = -(π x))
  (hr : ∀ x, PreservesRows RealFrame.side (π x))
  (D : SpinPlanes n c → g)
  (hd : ∀ i, π (D i) = skewUnit (f.axis (planeStart i)) (f.axis (planeEnd i)))

include hd in
theorem large_plane_action (ε : ℂ) (i : SpinPlanes n c) :
    frameLieAction F π hπ hr _ f.large_full ε (D i) =
      firstGenerator (rowGenerator F ε) i := by
  let a := fun i : Fin n ↦ f.axis (.inl i)
  change rowMatrixGenerator F ε ((π (D i)).submatrix a a) = _
  rw [hd]
  cases i with
  | inl p =>
    have h : (skewUnit (f.axis (.inl p.val.1)) (f.axis (.inl p.val.2))).submatrix a a =
        skewUnit p.val.1 p.val.2 := by
      ext
      simp [skewUnit,Matrix.single_apply,a]
    rw [planeStart,planeEnd,h,rowMatrixGenerator_plane F ε p.property] <;> rfl
  | inr p =>
    have h : (skewUnit (f.axis (.inr p.val.1)) (f.axis (.inr p.val.2))).submatrix a a = 0 := by
      ext
      simp [skewUnit,Matrix.single_apply,a]
    rw [planeStart,planeEnd,h,map_zero] <;> rfl

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)

include hd in
theorem small_plane_action (δ : ℂ) (i : SpinPlanes n c) :
    frameLieAction G π hπ hr _ f.small_full δ (D i) =
      secondGenerator (rowGenerator G δ) i := by
  let a := fun i : Fin c ↦ f.axis (.inr i)
  change rowMatrixGenerator G δ ((π (D i)).submatrix a a) = _
  rw [hd]
  cases i with
  | inl p =>
    have h : (skewUnit (f.axis (.inl p.val.1)) (f.axis (.inl p.val.2))).submatrix a a = 0 := by
      ext
      simp [skewUnit,Matrix.single_apply,a]
    rw [planeStart,planeEnd,h,map_zero] <;> rfl
  | inr p =>
    have h : (skewUnit (f.axis (.inr p.val.1)) (f.axis (.inr p.val.2))).submatrix a a =
        skewUnit p.val.1 p.val.2 := by
      ext
      simp [skewUnit,Matrix.single_apply,a]
    rw [planeStart,planeEnd,h,rowMatrixGenerator_plane G δ p.property] <;> rfl

end ClassicalFPP.SectionSeven.Axes
