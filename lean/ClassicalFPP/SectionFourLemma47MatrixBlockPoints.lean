import ClassicalFPP.MatrixSupportedLie
import ClassicalFPP.SectionFourLemma47NativeBlockCoordinate
import ClassicalFPP.PointRepresentation
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Finset.NoncommProd

/-! Complex points of the compact block matrix groups and their native differentials. -/

noncomputable section
open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J] (label : Fin n → J)
local notation "I" => Fin n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] A₀
local notation "F" a:max => {i : Fin n // label i = a}
local notation "D" a:max => {i : Fin n // label i ≠ a}
private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

/-- The product of original general linear groups of the separate blocks. -/
abbrev matrixBlockPoints := ∀ a : J, Matrix.GeneralLinearGroup (F a) ℂ

/-- The actual block matrices as native matrices in the ambient group. -/
def matrixBlockPointsEmbedding : matrixBlockPoints label →* Matrix.GeneralLinearGroup I ℂ :=
  (Units.map ((Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sigmaFiberEquiv label)).toMonoidHom.comp
    (Matrix.blockDiagonal'RingHom (fun a ↦ F a) ℂ).toMonoidHom)).comp MulEquiv.piUnits.symm.toMonoidHom

private theorem matrixBlockPointsEmbedding_reindex (x : matrixBlockPoints label) :
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sigmaFiberEquiv label)).symm (matrixBlockPointsEmbedding label x).val =
      Matrix.blockDiagonal' (fun a ↦ (x a).val) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sigmaFiberEquiv label)
  let y := Matrix.blockDiagonal' (fun a ↦ (x a).val)
  change E.symm (E y) = y
  exact E.symm_apply_apply y

private theorem matrixBlockPointsEmbedding_same (x : matrixBlockPoints label) (a : J) (i j : F a) :
    (matrixBlockPointsEmbedding label x).val i.val j.val = (x a).val i j := by
  let F₀ := fun H : Matrix (Σ a, F a) (Σ a, F a) ℂ ↦ H ⟨a, i⟩ ⟨a, j⟩
  exact (congrArg F₀ (matrixBlockPointsEmbedding_reindex label x)).trans
    (Matrix.blockDiagonal'_apply_eq _ _ _ _)

private theorem matrixBlockPointsEmbedding_ne (x : matrixBlockPoints label) {a b : J} (hab : a ≠ b)
    (i : F a) (j : F b) : (matrixBlockPointsEmbedding label x).val i.val j.val = 0 := by
  let F₀ := fun H : Matrix (Σ a, F a) (Σ a, F a) ℂ ↦ H ⟨a, i⟩ ⟨b, j⟩
  exact (congrArg F₀ (matrixBlockPointsEmbedding_reindex label x)).trans
    (Matrix.blockDiagonal'_apply_ne _ _ _ hab)

theorem matrixBlockPointsEmbedding_apply (x : matrixBlockPoints label) (i j : I) :
    (matrixBlockPointsEmbedding label x).val i j =
      if h : label i = label j then (x (label i)).val ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0 := by
  split
  · rename_i h
    exact matrixBlockPointsEmbedding_same label x (label i) ⟨i, rfl⟩ ⟨j, h.symm⟩
  · rename_i h
    exact matrixBlockPointsEmbedding_ne label x h ⟨i, rfl⟩ ⟨j, rfl⟩

theorem matrixBlockPointsEmbedding_injective : Function.Injective (matrixBlockPointsEmbedding label) := by
  intro x y h
  have hmat := congrArg (fun g : Matrix.GeneralLinearGroup I ℂ ↦
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sigmaFiberEquiv label)).symm g.val) h
  rw [matrixBlockPointsEmbedding_reindex, matrixBlockPointsEmbedding_reindex] at hmat
  exact funext (fun a ↦ Units.ext (congrFun (Matrix.blockDiagonal'_injective hmat) a))

/-- An invertible matrix preserving all blocks, whose inverse also
preserves them, is the block matrix of its individual restrictions. -/
theorem matrixBlockPointsEmbedding_of_supported (x : Matrix.GeneralLinearGroup I ℂ)
    (hx : x.val ∈ matrixBlockLie label) (hi : (x⁻¹).val ∈ matrixBlockLie label) :
    ∃ y : matrixBlockPoints label, matrixBlockPointsEmbedding label y = x := by
  let e := Equiv.sigmaFiberEquiv label
  let y := (Matrix.reindexAlgEquiv ℂ ℂ e).symm x.val
  let z := (Matrix.reindexAlgEquiv ℂ ℂ e).symm (x⁻¹).val
  have diag (g : Matrix I I ℂ) (hg : g ∈ matrixBlockLie label) :
      Matrix.blockDiagonal' (fun a ↦ g.submatrix (Subtype.val : (F a) → I) Subtype.val) =
        (Matrix.reindexAlgEquiv ℂ ℂ e).symm g := by
    ext ⟨a, i⟩ ⟨b, j⟩
    change Matrix.blockDiagonal' (fun a ↦ g.submatrix (Subtype.val : (F a) → I) (Subtype.val : (F a) → I))
      ⟨a, i⟩ ⟨b, j⟩ = g i.val j.val
    by_cases he : a = b
    · subst b
      exact Matrix.blockDiagonal'_apply_eq _ _ _ _
    · exact (Matrix.blockDiagonal'_apply_ne _ _ _ he).trans
        (hg i.val j.val (fun h ↦ he (i.property.symm.trans (h.trans j.property)))).symm
  let A : ∀ a, Matrix (F a) (F a) ℂ := fun a ↦ x.val.submatrix Subtype.val Subtype.val
  let D₀ : ∀ a, Matrix (F a) (F a) ℂ := fun a ↦ (x⁻¹).val.submatrix Subtype.val Subtype.val
  let E := (Matrix.reindexAlgEquiv ℂ ℂ e).symm
  have hA : Matrix.blockDiagonal' A = y := diag x.val hx
  have hD : Matrix.blockDiagonal' D₀ = z := diag (x⁻¹).val hi
  have hyz : y * z = 1 := (E.map_mul _ _).symm.trans (by rw [Units.mul_inv, map_one])
  have hzy : z * y = 1 := (E.map_mul _ _).symm.trans (by rw [Units.inv_mul, map_one])
  have h1 : A * D₀ = 1 := by
    apply Matrix.blockDiagonal'_injective
    change Matrix.blockDiagonal' (fun a ↦ A a * D₀ a) = Matrix.blockDiagonal' 1
    rw [Matrix.blockDiagonal'_mul, hA, hD, Matrix.blockDiagonal'_one]
    exact hyz
  have h2 : D₀ * A = 1 := by
    apply Matrix.blockDiagonal'_injective
    change Matrix.blockDiagonal' (fun a ↦ D₀ a * A a) = Matrix.blockDiagonal' 1
    rw [Matrix.blockDiagonal'_mul, hA, hD, Matrix.blockDiagonal'_one]
    exact hzy
  let u : matrixBlockPoints label := fun a ↦ ⟨A a, D₀ a, congrFun h1 a, congrFun h2 a⟩
  refine ⟨u, Units.ext ?_⟩
  change E.symm (Matrix.blockDiagonal' A) = _
  rw [hA]
  exact E.symm_apply_apply x.val

local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points

def blockAxesOfEquiv {m : ℕ} (a : J) (f : F a ≃ Fin m) : Fin m ⊕ (D a) ≃ I :=
  (f.symm.sumCongr (Equiv.refl (D a))).trans (Equiv.sumCompl (fun i ↦ label i = a))

def blockAxes (a : J) : Fin (Fintype.card (F a)) ⊕ (D a) ≃ I :=
  blockAxesOfEquiv label a (Fintype.equivFin (F a))

private theorem blockAxes_inl (a : J) (i : Fin (Fintype.card (F a))) :
    label (blockAxes label a (.inl i)) = a := ((Fintype.equivFin (F a)).symm i).property

private theorem blockAxes_inr (a : J) (i : D a) :
    label (blockAxes label a (.inr i)) ≠ a := i.property

theorem matrixBlockPointsEmbedding_single {m : ℕ} (a : J)
    (f : F a ≃ Fin m) (x : Matrix.GeneralLinearGroup (F a) ℂ) :
    ((matrixBlockPointsEmbedding label (Pi.mulSingle a x)).val).submatrix
      (blockAxesOfEquiv label a f) (blockAxesOfEquiv label a f) =
        Matrix.fromBlocks (x.val.submatrix f.symm f.symm)
          0 0 (1 : Matrix (D a) (D a) ℂ) := by
  let e := blockAxesOfEquiv label a f
  have hleft (i : Fin m) : label (e (.inl i)) = a := (f.symm i).property
  have hright (i : D a) : label (e (.inr i)) ≠ a := i.property
  ext (i | i) (j | j)
  · change (matrixBlockPointsEmbedding label (Pi.mulSingle a x)).val (f.symm i).val (f.symm j).val =
      x.val (f.symm i) (f.symm j)
    rw [matrixBlockPointsEmbedding_same label _ a, Pi.mulSingle_eq_same]
  · have h : label (e (.inl i)) ≠ label (e (.inr j)) :=
      fun h ↦ hright j (h.symm.trans (hleft i))
    rw [Matrix.submatrix_apply, matrixBlockPointsEmbedding_apply, dif_neg h, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · have h : label (e (.inr i)) ≠ label (e (.inl j)) :=
      fun h ↦ hright i (h.trans (hleft j))
    rw [Matrix.submatrix_apply, matrixBlockPointsEmbedding_apply, dif_neg h, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [Matrix.submatrix_apply, matrixBlockPointsEmbedding_apply, Matrix.fromBlocks_apply₂₂]
    by_cases h : label (e (.inr i)) = label (e (.inr j))
    · rw [dif_pos h]
      have hi := hright i
      rw [Pi.mulSingle_eq_of_ne hi]
      simp [Matrix.one_apply, Subtype.ext_iff]
    · rw [dif_neg h, Matrix.one_apply]
      exact (if_neg (fun he ↦ h (congrArg (fun k : D a ↦ label (e (.inr k))) he))).symm

/-- The complex block representation is the original compact action
restricted to the indicated block matrices. -/
def matrixBlockPointRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) : Representation ℂ (matrixBlockPoints label) V :=
  (pointRepresentation c).comp ((lemma47NativePointOfMatrixHom n).comp (matrixBlockPointsEmbedding label))

theorem matrixBlockPointRepresentation_single_inAxes {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (c : RationalRepresentation A₀ V) (a : J) (f : F a ≃ Fin m)
    (x : Matrix.GeneralLinearGroup (F a) ℂ) (v : V) :
    matrixBlockPointRepresentation label c (Pi.mulSingle a x) v =
      atPoint ((lemma47NativePointOfMatrix m
        (Units.map (Matrix.reindexAlgEquiv ℂ ℂ f).toMonoidHom x)).ofConv.comp
          (lemma47NativeBlockCoordinate (blockAxesOfEquiv label a f)).toAlgHom) c v := by
  let e := blockAxesOfEquiv label a f
  let y := Units.map (Matrix.reindexAlgEquiv ℂ ℂ f).toMonoidHom x
  let q := lemma47NativePointOfMatrix m y
  let t := lemma47NativePointOfMatrix n (matrixBlockPointsEmbedding label (Pi.mulSingle a x))
  let s := toConv (q.ofConv.comp (lemma47NativeBlockCoordinate e).toAlgHom)
  suffices h : t = s by
    exact congrArg (fun p : WithConv (B →ₐ[ℂ] ℂ) ↦ atPoint p.ofConv c v) h
  apply lemma47NativePoint_injective n
  apply Units.ext
  apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
  change (N t).val.submatrix e e = (N s).val.submatrix e e
  unfold t
  rw [lemma47NativePointOfMatrix_apply, matrixBlockPointsEmbedding_single label a f]
  have h := lemma47NativeBlockCoordinate_atPoint e q
  dsimp only at h
  rw [lemma47NativePointOfMatrix_apply] at h
  exact h.symm

theorem matrixBlockPointRepresentation_single {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) (a : J) (x : Matrix.GeneralLinearGroup (F a) ℂ) (v : V) :
    matrixBlockPointRepresentation label c (Pi.mulSingle a x) v =
      atPoint ((lemma47NativePointOfMatrix (Fintype.card (F a))
        (Units.map (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (F a))).toMonoidHom x)).ofConv.comp
          (lemma47NativeBlockCoordinate (blockAxes label a)).toAlgHom) c v :=
  matrixBlockPointRepresentation_single_inAxes label c a (Fintype.equivFin (F a)) x v

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem embeddedBlock_supported (a : J) (X : Matrix (Fin (Fintype.card (F a))) (Fin (Fintype.card (F a))) ℂ) :
    Matrix.reindex (blockAxes label a) (blockAxes label a)
      (Matrix.fromBlocks X 0 0 (0 : Matrix (D a) (D a) ℂ)) ∈ matrixBlockLie label := by
  intro i j h
  let e := blockAxes label a
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j
  · exact (h ((blockAxes_inl label a i).trans (blockAxes_inl label a j).symm)).elim
  all_goals simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]

/-- Stability under the block Lie algebra implies stability under the
actual product of complex general linear groups. -/
theorem matrixBlockPointRepresentation_stable_of_lie (c : RationalRepresentation A₀ V)
    (S : Submodule ℂ V) (hS : ∀ X ∈ matrixBlockLie label, ∀ v ∈ S, originalCompactMatrixAction n c X v ∈ S)
    (g : matrixBlockPoints label) (v : V) (hv : v ∈ S) :
    matrixBlockPointRepresentation label c g v ∈ S := by
  let ρ := matrixBlockPointRepresentation label c
  have hsingle (a : J) : ∀ v ∈ S, ρ (Pi.mulSingle a (g a)) v ∈ S := by
    intro z hz
    rw [show ρ (Pi.mulSingle a (g a)) z = _ from
      matrixBlockPointRepresentation_single label c a (g a) z]
    apply lemma47NativeBlock_stable_atPoint (blockAxes label a) c S _ _ z hz
    exact fun X w hw ↦ hS _ (embeddedBlock_supported label a X) w hw
  have h : ∀ z ∈ S, ρ g z ∈ S := by
    rw [← Finset.noncommProd_mulSingle g]
    apply Finset.noncommProd_induction _ _ _
      (fun q : matrixBlockPoints label ↦ ∀ z ∈ S, ρ q z ∈ S)
    · intro x y hx hy z hz
      rw [map_mul ρ, Module.End.mul_apply]
      exact hx _ (hy _ hz)
    · intro z hz
      rw [map_one ρ]
      exact hz
    · exact fun a _ ↦ hsingle a
  exact h v hv

private theorem contained_unit_embedded (c : RationalRepresentation A₀ V) (S : Submodule ℂ V)
    (hS : ∀ g : matrixBlockPoints label, ∀ v ∈ S, matrixBlockPointRepresentation label c g v ∈ S)
    (i j : I) (hij : label i = label j) (z : ℂ) (v : V) (hv : v ∈ S) :
    originalCompactMatrixAction n c (Matrix.single i j z) v ∈ S := by
  let a := label i
  let e := blockAxes label a
  let c₀ := Fintype.equivFin (F a)
  let i₀ := c₀ ⟨i, rfl⟩
  let j₀ := c₀ ⟨j, hij.symm⟩
  have hi : e (.inl i₀) = i := by
    change ((c₀.symm (c₀ ⟨i, rfl⟩)) : I) = i
    rw [Equiv.symm_apply_apply]
  have hj : e (.inl j₀) = j := by
    change ((c₀.symm (c₀ ⟨j, hij.symm⟩)) : I) = j
    rw [Equiv.symm_apply_apply]
  have hmat : Matrix.reindex e e (Matrix.fromBlocks (Matrix.single i₀ j₀ z) 0 0
      (0 : Matrix (D a) (D a) ℂ)) = Matrix.single i j z := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ e).symm.injective
    ext (u | u) (w | w)
    all_goals
      change Matrix.fromBlocks (Matrix.single i₀ j₀ z) 0 0 (0 : Matrix (D a) (D a) ℂ) _ _ =
        Matrix.single i j z (e _) (e _)
      rw [← hi, ← hj]
      simp [Matrix.single_apply, e.injective.eq_iff]
  rw [← hmat]
  apply lemma47NativeBlock_stable_of_points e c S _ _ _ hv
  intro p w hw
  let q := (originalNativeSymplecticMatrixCoordinates (Fintype.card (F a))).points (toConv p)
  let x := Units.map (Matrix.reindexAlgEquiv ℂ ℂ c₀.symm).toMonoidHom q
  have hx := hS (Pi.mulSingle a x) w hw
  rw [matrixBlockPointRepresentation_single] at hx
  have hq : Units.map (Matrix.reindexAlgEquiv ℂ ℂ c₀).toMonoidHom x = q := by
    apply Units.ext
    exact (Matrix.reindexAlgEquiv ℂ ℂ c₀).apply_symm_apply q.val
  rw [hq] at hx
  have hp : lemma47NativePointOfMatrix (Fintype.card (F a)) q = toConv p := by
    apply lemma47NativePoint_injective
    exact lemma47NativePointOfMatrix_apply _ _
  rwa [hp] at hx

/-- The actual product representations and the block Lie algebra have
exactly the same invariant subspaces. -/
theorem matrixBlockPointRepresentation_lie_of_stable (c : RationalRepresentation A₀ V)
    (S : Submodule ℂ V)
    (hS : ∀ g : matrixBlockPoints label, ∀ v ∈ S, matrixBlockPointRepresentation label c g v ∈ S)
    (X : Matrix I I ℂ) (hX : X ∈ matrixBlockLie label) (v : V) (hv : v ∈ S) :
    originalCompactMatrixAction n c X v ∈ S := by
  nth_rw 1 [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases h : label i = label j
  · exact contained_unit_embedded label c S hS i j h (X i j) v hv
  · simpa only [hX i j h, Matrix.single_zero, map_zero, LinearMap.zero_apply] using S.zero_mem

/-- Group constituents and Lie algebra constituents are identified on
the same subspaces, using the original block inclusion. -/
def matrixBlockPointSubspaceEquiv (c : RationalRepresentation A₀ V) :
    letI : LieRingModule (matrixBlockLie label) V :=
      LieRingModule.compLieHom V ((originalCompactMatrixAction n c).comp (matrixBlockLie label).incl)
    letI : LieModule ℂ (matrixBlockLie label) V :=
      LieModule.compLieHom V ((originalCompactMatrixAction n c).comp (matrixBlockLie label).incl)
    Subrepresentation (matrixBlockPointRepresentation label c) ≃o LieSubmodule ℂ (matrixBlockLie label) V := by
  letI : LieRingModule (matrixBlockLie label) V :=
    LieRingModule.compLieHom V ((originalCompactMatrixAction n c).comp (matrixBlockLie label).incl)
  letI : LieModule ℂ (matrixBlockLie label) V :=
    LieModule.compLieHom V ((originalCompactMatrixAction n c).comp (matrixBlockLie label).incl)
  exact
    { toFun := fun U ↦ { U.toSubmodule with
        lie_mem := fun {X} {v} hv ↦ matrixBlockPointRepresentation_lie_of_stable label c U.toSubmodule
          (fun g w hw ↦ U.apply_mem_toSubmodule g hw) X.val X.property v hv }
      invFun := fun U ↦ ⟨U.toSubmodule, fun g v hv ↦ matrixBlockPointRepresentation_stable_of_lie label c
        U.toSubmodule (fun X hx z hz ↦ U.lie_mem (x := ⟨X, hx⟩) hz) g v hv⟩
      left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
      right_inv := fun _ ↦ LieSubmodule.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }

end ClassicalFPP.SectionFour
