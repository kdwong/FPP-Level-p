import ClassicalFPP.SectionFiveExchangeOriginalCompact
import ClassicalFPP.SectionFiveQuaternionicOrdinaryProjection
import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitFibre
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalAction
import ClassicalFPP.EnvelopingAdjunction

/-! The original first-line end factor with the full residual factor,
inside an arbitrary original ordinary quaternionic datum. Unverified draft. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
universe u
variable (n m : ℕ)
local notation "s" => n + 1
local notation "L" => Fin m ⊕ (Fin 1 ⊕ Fin 1)
local notation "C" => Fin n ⊕ Fin n
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
private abbrev firstEndAmbientLie (r t : ℕ) := ℂ ⊗[ℝ] quaternionicSymplecticRealLie
  (signaturePlaneSign (Fin (r + t)) (Fin r))
private abbrev firstEndCanonicalFrame (r t : ℕ) :=
  LieEquiv.trans (quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (r + t)) (Fin r)) (signaturePlaneSign_square _ _))
    (quaternionicOrdinaryCanonicalLieEquiv r t)
local notation "g" => firstEndAmbientLie
local notation "Φ" => firstEndCanonicalFrame

private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ (g r t) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))

/-- The actual first line and the full original residual coordinates
are separated from the remaining line coordinates. -/
def quaternionicFirstEndIndices : L ⊕ C ≃ A where
  toFun
    | .inl (.inl z) => .inl z
    | .inl (.inr (.inl _)) => .inr (.inl 0)
    | .inl (.inr (.inr _)) => .inr (.inr 0)
    | .inr (.inl j) => .inr (.inl j.succ)
    | .inr (.inr j) => .inr (.inr j.succ)
  invFun
    | .inl z => .inl (.inl z)
    | .inr (.inl i) => Fin.cases (.inl (.inr (.inl 0))) (fun j ↦ .inr (.inl j)) i
    | .inr (.inr i) => Fin.cases (.inl (.inr (.inr 0))) (fun j ↦ .inr (.inr j)) i
  left_inv a := by
    rcases a with (z | (i | i)) | (j | j)
    · rfl
    · fin_cases i; rfl
    · fin_cases i; rfl
    · rfl
    · rfl
  right_inv a := by
    rcases a with z | (i | i)
    · rfl
    · cases i using Fin.cases <;> rfl
    · cases i using Fin.cases <;> rfl

local notation "E" => quaternionicFirstEndIndices n m

def quaternionicFirstEndBlocks :
    (LieAlgebra.Symplectic.sp L ℂ × LieAlgebra.Symplectic.sp C ℂ) →ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp A ℂ :=
  (symplecticCoordinateLieEquiv E).toLieHom.comp (quaternionicCompactBlockLieHom L C)

local notation "B" => quaternionicFirstEndBlocks n m

/-- The original end Lie algebra Sp(m+1,1), with the full original
residual factor, is included using the established symplectic frames. -/
def quaternionicFirstEndLieHom : g 1 m →ₗ⁅ℂ⁆ g s m :=
  (Φ s m).symm.toLieHom.comp
    ((B).comp ((LieHom.inl ℂ (LieAlgebra.Symplectic.sp L ℂ)
      (LieAlgebra.Symplectic.sp C ℂ)).comp (Φ 1 m).toLieHom))

local notation "f" => quaternionicFirstEndLieHom n m

theorem quaternionicFirstEndLieHom_coordinates (X : g 1 m) :
    (Φ s m) ((f) X) = (B) ((Φ 1 m) X, 0) := (Φ s m).apply_symm_apply _

theorem quaternionicFirstEndLieHom_injective : Function.Injective (f) := by
  intro X Y h
  have hb : (B) ((Φ 1 m) X, 0) = (B) ((Φ 1 m) Y, 0) := by
    simpa only [quaternionicFirstEndLieHom_coordinates] using congrArg (Φ s m) h
  have hi : Function.Injective (B) :=
    (symplecticCoordinateLieEquiv E).injective.comp (quaternionicCompactBlockLieHom_injective L C)
  exact (Φ 1 m).injective (congrArg Prod.fst (hi hb))

private theorem firstEnd_split_blocks (d : Fin s → ℝ) :
    (Φ s m) ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d) =
      (B) ((Φ 1 m) ((1 : ℂ) ⊗ₜ[ℝ]
        quaternionicResidualSplitElement 1 m ![d 0]),
        (minusculeDiagonal (Sum.elim (fun i : Fin n ↦ (d i.succ : ℂ))
          (fun i : Fin n ↦ (d i.succ : ℂ)))).val) := by
  rw [quaternionicOriginalSplit_canonical, quaternionicOriginalSplit_canonical]
  change (minusculeDiagonal _).val = symplecticCoordinateLieEquiv E
    (quaternionicCompactBlockLieHom L C _)
  rw [quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
  apply congrArg (fun w : A → ℂ ↦ (minusculeDiagonal w).val)
  funext a
  obtain ⟨a, rfl⟩ := (E).surjective a
  simp only [Equiv.symm_apply_apply]
  rcases a with (z | (i | i)) | (j | j)
  · rfl
  · fin_cases i; rfl
  · fin_cases i; rfl
  · rfl
  · rfl

/-- The full original split adjoint action restricts to the actual end
split adjoint action. The other inducing lines act only on the complement. -/
theorem quaternionicFirstEndLieHom_bracket_split (d : Fin s → ℝ) (X : g 1 m) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) X⁆ =
      (f) ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![d 0], X⁆ := by
  apply (Φ s m).injective
  change (Φ s m) ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) X⁆ =
    (Φ s m) ((f) ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![d 0], X⁆)
  rw [(Φ s m).map_lie, firstEnd_split_blocks,
    quaternionicFirstEndLieHom_coordinates, quaternionicFirstEndLieHom_coordinates,
    ← (B).map_lie]
  apply congrArg (B)
  exact Prod.ext ((Φ 1 m).map_lie _ _).symm (lie_zero _)

theorem quaternionicFirstEndLieHom_parabolic (d : Fin s → ℝ) (X : g 1 m)
    (hX : X ∈ quaternionicResidualOrdinaryParabolic 1 m ![d 0]) :
    (f) X ∈ quaternionicResidualOrdinaryParabolic s m d := by
  have hle : (quaternionicResidualOrdinaryParabolic 1 m ![d 0]).toSubmodule ≤
      (quaternionicResidualOrdinaryParabolic s m d).toSubmodule.comap (f).toLinearMap := by
    change (⨆ r : {r : ℝ // 0 ≤ r}, _) ≤ _
    refine iSup_le fun r ↦ ?_
    intro Y hY
    apply Submodule.mem_iSup_of_mem r
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) Y⁆ =
      ((r : ℝ) : ℂ) • (f) Y
    have he : ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![d 0], Y⁆ =
        ((r : ℝ) : ℂ) • Y := Module.End.mem_eigenspace_iff.mp hY
    rw [quaternionicFirstEndLieHom_bracket_split, he, map_smul]
  exact hle hX

set_option maxHeartbeats 600000 in
theorem quaternionicFirstEndLieHom_radical (d : Fin s → ℝ) (X : g 1 m)
    (hX : X ∈ quaternionicResidualOrdinaryRadical 1 m ![d 0]) :
    (f) X ∈ quaternionicResidualOrdinaryRadical s m d := by
  have hle : (quaternionicResidualOrdinaryRadical 1 m ![d 0]).toSubmodule ≤
      (quaternionicResidualOrdinaryRadical s m d).toSubmodule.comap (f).toLinearMap := by
    rw [quaternionicResidualOrdinaryRadical_eigenspaces 1 m ![d 0]]
    refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    intro Y hY
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    apply Submodule.mem_iSup_of_mem r
    apply Submodule.mem_iSup_of_mem hr
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) Y⁆ =
      (r : ℂ) • (f) Y
    have he : ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![d 0], Y⁆ =
        (r : ℂ) • Y := Module.End.mem_eigenspace_iff.mp hY
    rw [quaternionicFirstEndLieHom_bracket_split, he, map_smul]
  exact hle hX

/-- The original end split generator is the literal first-line split
generator of the full original datum. -/
theorem quaternionicFirstEndLieHom_split :
    (f) ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1]) =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m (Pi.single (0 : Fin s) (1 : ℝ)) := by
  let d : Fin s → ℝ := Pi.single 0 1
  have h0 : d 0 = 1 := by simp [d]
  have hc : Sum.elim (fun i : Fin n ↦ (d i.succ : ℂ))
      (fun i : Fin n ↦ (d i.succ : ℂ)) = (0 : C → ℂ) := by
    ext (i | i) <;> simp [d, Pi.single_apply]
  have hz : (minusculeDiagonal (0 : C → ℂ)).val =
      (0 : LieAlgebra.Symplectic.sp C ℂ) := by
    change SectionFour.symplecticLevi (Matrix.diagonal (0 : C → ℂ)) = 0
    rw [Matrix.diagonal_zero', map_zero]
  have h := firstEnd_split_blocks n m d
  rw [h0, hc, hz] at h
  apply (Φ s m).injective
  exact (quaternionicFirstEndLieHom_coordinates n m
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1])).trans h.symm

/-- The negative first-line coordinate and the remaining negative
coordinates in their original order. -/
def quaternionicFirstEndNegativeIndices : Fin 1 ⊕ Fin n ≃ Fin s :=
  (finSumFinEquiv (m := 1) (n := n)).trans (finCongr (Nat.add_comm 1 n))

/-- The first positive line and all original residual coordinates are
kept together; the remaining positive lines form the complement. -/
def quaternionicFirstEndPositiveIndices : Fin (1 + m) ⊕ Fin n ≃ Fin (s + m) :=
  ((finSumFinEquiv (m := 1) (n := m)).symm.sumCongr (Equiv.refl (Fin n))).trans
    ((Equiv.sumAssoc (Fin 1) (Fin m) (Fin n)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Equiv.sumComm (Fin m) (Fin n))).trans
        ((Equiv.sumAssoc (Fin 1) (Fin n) (Fin m)).symm.trans
          ((Equiv.sumCongr (quaternionicFirstEndNegativeIndices n) (Equiv.refl (Fin m))).trans
            (finSumFinEquiv (m := s) (n := m))))))

theorem quaternionicFirstEndPositiveIndices_residual (i : Fin m) :
    quaternionicFirstEndPositiveIndices n m (Sum.inl (i.natAdd 1)) = i.natAdd s := by
  simp [quaternionicFirstEndPositiveIndices, Equiv.sumAssoc, Equiv.sumComm]

theorem quaternionicFirstEndNegativeIndices_first :
    quaternionicFirstEndNegativeIndices n (Sum.inl (0 : Fin 1)) = 0 := by
  apply Fin.ext
  simp [quaternionicFirstEndNegativeIndices]

theorem quaternionicFirstEndPositiveIndices_first :
    quaternionicFirstEndPositiveIndices n m (Sum.inl (0 : Fin (1 + m))) = 0 := by
  have hz : (0 : Fin (1 + m)) = (0 : Fin 1).castAdd m := by
    apply Fin.ext
    simp
  rw [hz]
  apply Fin.ext
  simp [quaternionicFirstEndPositiveIndices, quaternionicFirstEndNegativeIndices,
    Equiv.sumAssoc, Equiv.sumComm]

theorem quaternionicFirstEndPositiveIndices_complement (i : Fin n) :
    quaternionicFirstEndPositiveIndices n m (Sum.inr i) = i.succ.castAdd m := by
  apply Fin.ext
  simp [quaternionicFirstEndPositiveIndices, quaternionicFirstEndNegativeIndices,
    Equiv.sumAssoc, Equiv.sumComm, Nat.add_comm]

theorem quaternionicFirstEndNegativeIndices_complement (i : Fin n) :
    quaternionicFirstEndNegativeIndices n (Sum.inr i) = i.succ := by
  apply Fin.ext
  simp [quaternionicFirstEndNegativeIndices, Nat.add_comm]

/-- The original defining axes of the end factor and the complementary
positive/negative line axes, before passing to the split frame. -/
def quaternionicFirstEndOriginalIndices :
    ((Fin (1 + m) ⊕ Fin 1) ⊕ (Fin n ⊕ Fin n)) ≃ (Fin (s + m) ⊕ Fin s) :=
  (Equiv.sumSumSumComm (Fin (1 + m)) (Fin 1) (Fin n) (Fin n)).trans
    (Equiv.sumCongr (quaternionicFirstEndPositiveIndices n m)
      (quaternionicFirstEndNegativeIndices n))

private def endBlockVectorExtension {I J K : Type*} (e : I ⊕ J ≃ K)
    (v : I ⊕ I → ℂ) : K ⊕ K → ℂ :=
  fun a ↦ Sum.elim v (fun _ : J ⊕ J ↦ 0)
    ((Equiv.sumSumSumComm I J I J) ((Equiv.sumCongr e e).symm a))

private def endCanonicalCoordinateFormula (r t : ℕ)
    (v : (Fin (r + t) ⊕ Fin r) ⊕ (Fin (r + t) ⊕ Fin r) → ℂ) :
    (Fin t ⊕ (Fin r ⊕ Fin r)) ⊕ (Fin t ⊕ (Fin r ⊕ Fin r)) → ℂ
  | .inl (.inl z) => v (.inl (.inl (z.natAdd r)))
  | .inl (.inr (.inl i)) =>
      (1 / 2 : ℂ) • (v (.inl (.inl (i.castAdd t))) + v (.inl (.inr i)))
  | .inl (.inr (.inr i)) =>
      (1 / 2 : ℂ) • (v (.inr (.inl (i.castAdd t))) + -v (.inr (.inr i)))
  | .inr (.inl z) => v (.inr (.inl (z.natAdd r)))
  | .inr (.inr (.inl i)) => v (.inr (.inl (i.castAdd t))) - -v (.inr (.inr i))
  | .inr (.inr (.inr i)) => -(v (.inl (.inl (i.castAdd t))) - v (.inl (.inr i)))

/-- Extending an original end defining vector by zero and then taking
the full canonical frame equals extending its original end canonical
coordinates by zero. The whole residual defining space is retained. -/
theorem quaternionicFirstEndCanonicalFrame_extension
    (v : (Fin (1 + m) ⊕ Fin 1) ⊕ (Fin (1 + m) ⊕ Fin 1) → ℂ) :
    quaternionicOrdinaryCanonicalEigenCoordinates s m
        (endBlockVectorExtension (quaternionicFirstEndOriginalIndices n m) v) =
      endBlockVectorExtension E (quaternionicOrdinaryCanonicalEigenCoordinates 1 m v) := by
  have hzs : (0 : Fin s).castAdd m = (0 : Fin (s + m)) := by
    apply Fin.ext
    rfl
  have hz1 : (0 : Fin 1).castAdd m = (0 : Fin (1 + m)) := by
    apply Fin.ext
    rfl
  have hp0 : (quaternionicFirstEndPositiveIndices n m).symm 0 =
      Sum.inl (0 : Fin (1 + m)) := by
    rw [← quaternionicFirstEndPositiveIndices_first n m, Equiv.symm_apply_apply]
  have hpr (i : Fin m) : (quaternionicFirstEndPositiveIndices n m).symm (i.natAdd s) =
      Sum.inl (i.natAdd 1) := by
    rw [← quaternionicFirstEndPositiveIndices_residual n m i, Equiv.symm_apply_apply]
  have hpc (i : Fin n) : (quaternionicFirstEndPositiveIndices n m).symm (i.succ.castAdd m) =
      Sum.inr i := by
    rw [← quaternionicFirstEndPositiveIndices_complement n m i, Equiv.symm_apply_apply]
  have hn0 : (quaternionicFirstEndNegativeIndices n).symm 0 = Sum.inl (0 : Fin 1) := by
    rw [← quaternionicFirstEndNegativeIndices_first n, Equiv.symm_apply_apply]
  have hnc (i : Fin n) : (quaternionicFirstEndNegativeIndices n).symm i.succ = Sum.inr i := by
    rw [← quaternionicFirstEndNegativeIndices_complement n i, Equiv.symm_apply_apply]
  ext a
  obtain ⟨a, rfl⟩ := (Equiv.sumCongr E E).surjective a
  let a₀ := (Equiv.sumCongr E E) a
  rcases a with ((z | (i | i)) | (j | j)) | ((z | (i | i)) | (j | j))
  all_goals first | fin_cases i | skip
  all_goals
    change endCanonicalCoordinateFormula s m
        (endBlockVectorExtension (quaternionicFirstEndOriginalIndices n m) v) a₀ =
      endBlockVectorExtension E (endCanonicalCoordinateFormula 1 m v) a₀
    simp [a₀, endCanonicalCoordinateFormula, endBlockVectorExtension,
      quaternionicFirstEndOriginalIndices, quaternionicFirstEndIndices,
      Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm, Function.comp_def,
      hp0, hpr, hpc, hn0, hnc, hzs, hz1, Fin.mk_zero']

private def endBlockVectorRestriction {I J K : Type*} (e : I ⊕ J ≃ K)
    (v : K ⊕ K → ℂ) : I ⊕ I → ℂ :=
  fun a ↦ v ((Equiv.sumCongr e e) ((Equiv.sumSumSumComm I J I J).symm (Sum.inl a)))

/-- Restricting the full canonical frame to the end defining coordinates
equals taking the original end frame after restriction to the original
end defining coordinates. This holds for every ambient defining vector. -/
theorem quaternionicFirstEndCanonicalFrame_restriction
    (v : (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s) → ℂ) :
    endBlockVectorRestriction E (quaternionicOrdinaryCanonicalEigenCoordinates s m v) =
      quaternionicOrdinaryCanonicalEigenCoordinates 1 m
        (endBlockVectorRestriction (quaternionicFirstEndOriginalIndices n m) v) := by
  have hzs : (0 : Fin s).castAdd m = (0 : Fin (s + m)) := by
    apply Fin.ext
    rfl
  have hz1 : (0 : Fin 1).castAdd m = (0 : Fin (1 + m)) := by
    apply Fin.ext
    rfl
  ext a
  let a₀ := a
  rcases a with ((z | (i | i)) | (z | (i | i)))
  all_goals first | fin_cases i | skip
  all_goals
    change endBlockVectorRestriction E (endCanonicalCoordinateFormula s m v) a₀ =
      endCanonicalCoordinateFormula 1 m
        (endBlockVectorRestriction (quaternionicFirstEndOriginalIndices n m) v) a₀
    simp [a₀, endCanonicalCoordinateFormula, endBlockVectorRestriction,
      quaternionicFirstEndOriginalIndices, quaternionicFirstEndIndices,
      Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm, Function.comp_def,
      quaternionicFirstEndPositiveIndices_residual, quaternionicFirstEndPositiveIndices_first,
      quaternionicFirstEndNegativeIndices_first, hzs, hz1, Fin.mk_zero']

private theorem endSymplecticBlocks_action {I J K : Type u}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K)
    (X : LieAlgebra.Symplectic.sp I ℂ) (v : K ⊕ K → ℂ) :
    (symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J (X, 0))).val.mulVec v =
      endBlockVectorExtension e (X.val.mulVec (endBlockVectorRestriction e v)) := by
  let G := (Equiv.sumCongr e e).symm.trans (Equiv.sumSumSumComm I J I J)
  change ((Matrix.fromBlocks X.val (0 : Matrix (I ⊕ I) (J ⊕ J) ℂ) 0 0).submatrix G G).mulVec v = _
  rw [Matrix.submatrix_mulVec_equiv]
  ext a
  simp only [Function.comp_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  rfl

private def firstEndOriginalBlocks :
    (LieAlgebra.Symplectic.sp (Fin (1 + m) ⊕ Fin 1) ℂ ×
      LieAlgebra.Symplectic.sp (Fin n ⊕ Fin n) ℂ) →ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp (Fin (s + m) ⊕ Fin s) ℂ :=
  (symplecticCoordinateLieEquiv (quaternionicFirstEndOriginalIndices n m)).toLieHom.comp
    (quaternionicCompactBlockLieHom (Fin (1 + m) ⊕ Fin 1) (Fin n ⊕ Fin n))

private theorem firstEndCanonicalFrame_blocks
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m) ⊕ Fin 1) ℂ) :
    quaternionicOrdinaryCanonicalLieEquiv s m (firstEndOriginalBlocks n m (X, 0)) =
      (B) (quaternionicOrdinaryCanonicalLieEquiv 1 m X, 0) := by
  apply Subtype.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v, rfl⟩ := (quaternionicOrdinaryCanonicalEigenCoordinates s m).surjective w
  rw [← quaternionicOrdinaryCanonicalLieEquiv_action]
  change quaternionicOrdinaryCanonicalEigenCoordinates s m
      ((symplecticCoordinateLieEquiv (quaternionicFirstEndOriginalIndices n m)
        (quaternionicCompactBlockLieHom (Fin (1 + m) ⊕ Fin 1) (Fin n ⊕ Fin n) (X, 0))).val.mulVec v) =
    (symplecticCoordinateLieEquiv E (quaternionicCompactBlockLieHom L C
      (quaternionicOrdinaryCanonicalLieEquiv 1 m X, 0))).val.mulVec
        (quaternionicOrdinaryCanonicalEigenCoordinates s m v)
  rw [endSymplecticBlocks_action, endSymplecticBlocks_action,
    quaternionicFirstEndCanonicalFrame_extension, quaternionicFirstEndCanonicalFrame_restriction,
    ← quaternionicOrdinaryCanonicalLieEquiv_action]

def quaternionicFirstEndPositiveCompactHom :
    LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ →ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ :=
  (symplecticCoordinateLieEquiv (quaternionicFirstEndPositiveIndices n m)).toLieHom.comp
    ((quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n)).comp
      (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
        (LieAlgebra.Symplectic.sp (Fin n) ℂ)))

def quaternionicFirstEndNegativeCompactHom :
    LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin s) ℂ :=
  (symplecticCoordinateLieEquiv (quaternionicFirstEndNegativeIndices n)).toLieHom.comp
    ((quaternionicCompactBlockLieHom (Fin 1) (Fin n)).comp
      (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
        (LieAlgebra.Symplectic.sp (Fin n) ℂ)))

/-- The actual compact tangent map from the original end compact product
to the original ambient compact product. The full positive residual
factor is included; both complementary compact blocks act by zero. -/
def quaternionicFirstEndCompactTangent :
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1)
      →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) :=
  (quaternionicCompactProductDefiningLieEquiv (s + m) s).symm.toLieHom.comp
    (((quaternionicFirstEndPositiveCompactHom n m).prodMap
      (quaternionicFirstEndNegativeCompactHom n)).comp
        (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).toLieHom)

/-- In the original defining matrix coordinates, the constructed compact
tangent has exactly the prescribed positive and negative compact blocks. -/
theorem quaternionicFirstEndCompactTangent_matrix
    (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1)) :
    quaternionicSymplecticComplexification
        (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _)
        (quaternionicCompactOriginalTangentInclusion (s + m) s
          (quaternionicFirstEndCompactTangent n m Z)) =
      quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
        (quaternionicFirstEndPositiveCompactHom n m
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1) Z).1,
         quaternionicFirstEndNegativeCompactHom n
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1) Z).2) := by
  let D := quaternionicCompactProductDefiningLieEquiv (s + m) s
  let C₀ := quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (s + m)) (Fin s)) (signaturePlaneSign_square _ _)
  let K := quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
  let V₀ := (quaternionicFirstEndPositiveCompactHom n m
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1) Z).1,
    quaternionicFirstEndNegativeCompactHom n
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1) Z).2)
  change C₀ (C₀.symm (K (D (D.symm V₀)))) = K V₀
  exact (C₀.apply_symm_apply _).trans (congrArg K (D.apply_symm_apply V₀))

set_option maxHeartbeats 900000 in
private theorem firstEndOriginalBlocks_compact
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    firstEndOriginalBlocks n m
        (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin 1) (X, Y), 0) =
      quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
        (quaternionicFirstEndPositiveCompactHom n m X, quaternionicFirstEndNegativeCompactHom n Y) := by
  let e := Equiv.sumCongr (quaternionicFirstEndPositiveIndices n m)
    (quaternionicFirstEndNegativeIndices n)
  let e' := Equiv.sumCongr e e
  apply Subtype.ext
  change symplecticCoordinateReindex (quaternionicFirstEndOriginalIndices n m)
      ((quaternionicCompactBlockCoordinates (Fin (1 + m) ⊕ Fin 1) (Fin n ⊕ Fin n)).symm
        (Matrix.fromBlocks
          ((quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin 1)).symm
            (Matrix.fromBlocks X.val 0 0 Y.val)) 0 0 0)) =
    (quaternionicCompactBlockCoordinates (Fin (s + m)) (Fin s)).symm
      (Matrix.fromBlocks
        (symplecticCoordinateReindex (quaternionicFirstEndPositiveIndices n m)
          ((quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin n)).symm
            (Matrix.fromBlocks X.val 0 0 0))) 0 0
        (symplecticCoordinateReindex (quaternionicFirstEndNegativeIndices n)
          ((quaternionicCompactBlockCoordinates (Fin 1) (Fin n)).symm
            (Matrix.fromBlocks Y.val 0 0 0))))
  ext a b
  obtain ⟨a, rfl⟩ := e'.surjective a
  obtain ⟨b, rfl⟩ := e'.surjective b
  rcases a with ((i | j) | (k | l)) | ((i | j) | (k | l))
  all_goals rcases b with ((i' | j') | (k' | l')) | ((i' | j') | (k' | l'))
  all_goals simp [quaternionicFirstEndOriginalIndices,
    symplecticCoordinateReindex, quaternionicCompactBlockCoordinates,
    Matrix.symm_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.fromBlocks, Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm,
    Function.comp_def, e, e']

/-- The end compact tangent and the end Lie inclusion are the same
original ambient inclusion on every original end compact tangent vector. -/
theorem quaternionicFirstEndCompactTangent_inclusion
    (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1)) :
    quaternionicCompactOriginalTangentInclusion (s + m) s
        (quaternionicFirstEndCompactTangent n m Z) =
      (f) (quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z) := by
  let F₀ : g s m ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp A ℂ := Φ s m
  let C₁ := quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)
  let D := quaternionicCompactProductDefiningLieEquiv (1 + m) 1
  let X := quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin 1) (D Z)
  have hsmall : C₁ (quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z) = X :=
    C₁.apply_symm_apply X
  apply F₀.injective
  exact (congrArg (quaternionicOrdinaryCanonicalLieEquiv s m)
    ((quaternionicFirstEndCompactTangent_matrix n m Z).trans
      (firstEndOriginalBlocks_compact n m (D Z).1 (D Z).2).symm)).trans
    ((firstEndCanonicalFrame_blocks n m X).trans
      ((congrArg (fun U : LieAlgebra.Symplectic.sp (Fin (1 + m) ⊕ Fin 1) ℂ ↦
          (B) (quaternionicOrdinaryCanonicalLieEquiv 1 m U, 0)) hsmall.symm).trans
        (quaternionicFirstEndLieHom_coordinates n m
          (quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z)).symm))

/-- Differentiation of an original rational compact map supplies its
end compact intertwining relation through the constructed inclusions. -/
theorem quaternionicFirstEndCompactMap_intertwines
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V]
    (S : Representations (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates)
    (j : letI := S.coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V S.V)
    (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1)) (v : V) :
    S.action ((f) (quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z)) (j v) =
      j (TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (quaternionicFirstEndCompactTangent n m Z)) v) := by
  letI := S.coaction
  have hd := LinearMap.congr_fun
    (S.differential (quaternionicFirstEndCompactTangent n m Z)) (j v)
  exact (congrArg (fun Y : g s m ↦ S.action Y (j v))
    (quaternionicFirstEndCompactTangent_inclusion n m Z).symm).trans
      (hd.trans (ClassicalFPP.RationalComodule.differential_natural
        (quaternionicFirstEndCompactTangent n m Z) j v))


end ClassicalFPP.SectionFive
