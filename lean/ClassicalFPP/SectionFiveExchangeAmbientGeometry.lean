import ClassicalFPP.SectionFiveExchangeOriginalParabolic
import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitFibre
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRadicalAction
import ClassicalFPP.SectionFiveExchangeCoinducedEvaluation
import ClassicalFPP.SectionFiveExchangeOriginalCompact
import Mathlib.Data.Matrix.Basis

/-! The original two-line exchange algebra inside an arbitrary ordinary
quaternionic datum, with its original split grading and parabolic.
The original ambient geometry and compact tangent are retained. -/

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
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (e : Fin 2 ↪ Fin s)
local notation "L" => Fin 0 ⊕ ExchangeIndex
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "ε₂" => signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "g₂" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε₂
private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))
local notation "Φ" =>
  LieEquiv.trans (quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _))
    (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "Φ₂" =>
  LieEquiv.trans (quaternionicSymplecticComplexification ε₂ (signaturePlaneSign_square _ _))
    (quaternionicOrdinaryCanonicalLieEquiv 2 0)

/-- Both complex coordinates of each chosen quaternionic line are retained. -/
def exchangeAmbientPositiveEmbedding : L ↪ A where
  toFun
    | .inl i => Fin.elim0 i
    | .inr (.inl i) => .inr (.inl (e i))
    | .inr (.inr i) => .inr (.inr (e i))
  inj' := by
    intro u v h
    rcases u with u | (u | u)
    · exact Fin.elim0 u
    · rcases v with v | (v | v)
      · exact Fin.elim0 v
      · exact congrArg (fun i : Fin 2 ↦ Sum.inr (Sum.inl i))
          (e.injective (Sum.inl.inj (Sum.inr.inj h)))
      · cases h
    · rcases v with v | (v | v)
      · exact Fin.elim0 v
      · cases h
      · exact congrArg (fun i : Fin 2 ↦ Sum.inr (Sum.inr i))
          (e.injective (Sum.inr.inj (Sum.inr.inj h)))

abbrev ExchangeAmbientComplement :=
  {a : A // a ∉ Set.range (exchangeAmbientPositiveEmbedding s m e)}

local notation "C" => ExchangeAmbientComplement s m e
local notation "ι" => exchangeAmbientPositiveEmbedding s m e

def exchangeAmbientPositiveEquiv : L ⊕ C ≃ A :=
  ((Equiv.ofInjective ι (ι).injective).sumCongr (Equiv.refl C)).trans
    (Equiv.sumCompl (fun a : A ↦ a ∈ Set.range ι))

local notation "E" => exchangeAmbientPositiveEquiv s m e

/-- The existing symplectic block inclusion, in the prescribed original
coordinates, including the unchanged complementary coordinates. -/
def exchangeAmbientBlocks :
    (LieAlgebra.Symplectic.sp L ℂ × LieAlgebra.Symplectic.sp C ℂ) →ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp A ℂ :=
  (symplecticCoordinateLieEquiv E).toLieHom.comp (quaternionicCompactBlockLieHom L C)

local notation "B" => exchangeAmbientBlocks s m e

/-- The original rank-two ambient Lie algebra embeds by the established
split frames and the existing symplectic block inclusion. -/
def exchangeAmbientRankTwoHom : g₂ →ₗ⁅ℂ⁆ g :=
  (Φ).symm.toLieHom.comp
    ((B).comp ((LieHom.inl ℂ (LieAlgebra.Symplectic.sp L ℂ)
      (LieAlgebra.Symplectic.sp C ℂ)).comp (Φ₂).toLieHom))

local notation "f" => exchangeAmbientRankTwoHom s m e

theorem exchangeAmbientRankTwoHom_coordinates (X : g₂) :
    (Φ) ((f) X) = (B) ((Φ₂) X, 0) := (Φ).apply_symm_apply _

theorem exchangeAmbientRankTwoHom_injective : Function.Injective (f) := by
  intro X Y h
  have hb : (B) ((Φ₂) X, 0) = (B) ((Φ₂) Y, 0) := by
    simpa only [exchangeAmbientRankTwoHom_coordinates] using congrArg (Φ) h
  have hi : Function.Injective (B) :=
    (symplecticCoordinateLieEquiv E).injective.comp (quaternionicCompactBlockLieHom_injective L C)
  exact (Φ₂).injective (congrArg Prod.fst (hi hb))

private theorem ambientSplit_coordinates (r t : ℕ) (d : Fin r → ℝ) :
    (LieEquiv.trans (quaternionicSymplecticComplexification
        (signaturePlaneSign (Fin (r + t)) (Fin r)) (signaturePlaneSign_square _ _))
      (quaternionicOrdinaryCanonicalLieEquiv r t))
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement r t d) =
      (minusculeDiagonal (fun a ↦ (quaternionicOrdinaryCanonicalSplitWeights r t d a : ℂ))).val := by
  exact quaternionicOriginalSplit_canonical r t d

private theorem ambientBlocks_diagonal (a : L → ℂ) (b : C → ℂ) :
    (B) ((minusculeDiagonal a).val, (minusculeDiagonal b).val) =
      (minusculeDiagonal (fun j ↦ Sum.elim a b ((E).symm j))).val := by
  have hb : quaternionicCompactBlockLieHom L C
      ((minusculeDiagonal a).val, (minusculeDiagonal b).val) =
      (minusculeDiagonal (Sum.elim a b)).val :=
    quaternionicCompactBlocks_diagonal L C a b
  exact (congrArg (symplecticCoordinateLieEquiv E) hb).trans
    (symplecticCoordinateLieEquiv_diagonal E (Sum.elim a b))

private theorem ambientSplit_blocks (d : Fin s → ℝ) :
    (Φ) ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d) =
      (B) ((Φ₂) ((1 : ℂ) ⊗ₜ[ℝ]
        quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i))),
        (minusculeDiagonal (fun a : C ↦
          (quaternionicOrdinaryCanonicalSplitWeights s m d a.val : ℂ))).val) := by
  let w : A → ℂ := fun a ↦ (quaternionicOrdinaryCanonicalSplitWeights s m d a : ℂ)
  let v : L → ℂ := fun a ↦
    (quaternionicOrdinaryCanonicalSplitWeights 2 0 (fun i ↦ d (e i)) a : ℂ)
  have hv (a : L) : v a = w (ι a) := by
    rcases a with a | (a | a)
    · exact Fin.elim0 a
    · rfl
    · rfl
  rw [ambientSplit_coordinates, ambientSplit_coordinates, ambientBlocks_diagonal]
  apply congrArg (fun v : A → ℂ ↦ (minusculeDiagonal v).val)
  funext a
  obtain ⟨q, rfl⟩ := (E).surjective a
  rcases q with q | q
  · have hE : E (Sum.inl q) = ι q := by
      simp [exchangeAmbientPositiveEquiv, Equiv.sumCompl_apply_inl]
    simpa only [Equiv.symm_apply_apply, Sum.elim_inl] using
      (congrArg w hE).trans (hv q).symm
  · simp only [Equiv.symm_apply_apply]
    rfl

/-- The full original split adjoint action restricts to the original
two-line split adjoint action. Complementary lines and residual axes do
not change this identity. -/
theorem exchangeAmbientRankTwoHom_bracket_split (d : Fin s → ℝ) (X : g₂) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) X⁆ =
      (f) ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i)), X⁆ := by
  apply (Φ).injective
  change (Φ) ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) X⁆ =
    (Φ) ((f) ⁅(1 : ℂ) ⊗ₜ[ℝ]
      quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i)), X⁆)
  rw [(Φ).map_lie, ambientSplit_blocks, exchangeAmbientRankTwoHom_coordinates,
    exchangeAmbientRankTwoHom_coordinates, ← (B).map_lie]
  apply congrArg (B)
  exact Prod.ext ((Φ₂).map_lie _ _).symm (lie_zero _)

/-- Split directions supported on the chosen two lines are the images
of the corresponding original rank-two split directions. -/
theorem exchangeAmbientRankTwoHom_split (d : Fin s → ℝ)
    (hd : ∀ i, i ∉ Set.range e → d i = 0) :
    (f) ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i))) =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d := by
  have hz : (fun a : C ↦ (quaternionicOrdinaryCanonicalSplitWeights s m d a.val : ℂ)) =
      (0 : C → ℂ) := by
    funext a
    rcases a with ⟨a, ha⟩
    rcases a with a | (a | a)
    · rfl
    · change (d a : ℂ) = 0
      rw [hd a (by
        rintro ⟨i, hi⟩
        exact ha ⟨Sum.inr (Sum.inl i), congrArg (fun j ↦ Sum.inr (Sum.inl j)) hi⟩)]
      exact Complex.ofReal_zero
    · change (d a : ℂ) = 0
      rw [hd a (by
        rintro ⟨i, hi⟩
        exact ha ⟨Sum.inr (Sum.inr i), congrArg (fun j ↦ Sum.inr (Sum.inr j)) hi⟩)]
      exact Complex.ofReal_zero
  have hz0 : (minusculeDiagonal (0 : C → ℂ)).val =
      (0 : LieAlgebra.Symplectic.sp C ℂ) := by
    change SectionFour.symplecticLevi (Matrix.diagonal (0 : C → ℂ)) = 0
    rw [Matrix.diagonal_zero', map_zero]
  have h := ambientSplit_blocks s m e d
  rw [hz, hz0] at h
  apply (Φ).injective
  exact (exchangeAmbientRankTwoHom_coordinates s m e
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i)))).trans h.symm

/-- The original nonnegative-grade parabolic maps into the full original
ordinary parabolic. This follows from the adjoint identity on each
eigenspace, with no additional flag-containment hypothesis. -/
theorem exchangeAmbientRankTwoHom_parabolic (d : Fin s → ℝ)
    (X : g₂) (hX : X ∈ quaternionicResidualOrdinaryParabolic 2 0 (fun i ↦ d (e i))) :
    (f) X ∈ quaternionicResidualOrdinaryParabolic s m d := by
  have hle : (quaternionicResidualOrdinaryParabolic 2 0 (fun i ↦ d (e i))).toSubmodule ≤
      (quaternionicResidualOrdinaryParabolic s m d).toSubmodule.comap (f).toLinearMap := by
    change (⨆ r : {r : ℝ // 0 ≤ r}, _) ≤ _
    refine iSup_le fun r ↦ ?_
    intro Y hY
    apply Submodule.mem_iSup_of_mem r
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) Y⁆ =
      ((r : ℝ) : ℂ) • (f) Y
    have he : ⁅(1 : ℂ) ⊗ₜ[ℝ]
        quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i)), Y⁆ =
      ((r : ℝ) : ℂ) • Y := Module.End.mem_eigenspace_iff.mp hY
    rw [exchangeAmbientRankTwoHom_bracket_split, he, map_smul]
  exact hle hX

/-- Strictly positive original grades remain strictly positive. -/
theorem exchangeAmbientRankTwoHom_radical (d : Fin s → ℝ)
    (X : g₂) (hX : X ∈ quaternionicResidualOrdinaryRadical 2 0 (fun i ↦ d (e i))) :
    (f) X ∈ quaternionicResidualOrdinaryRadical s m d := by
  have hle : (quaternionicResidualOrdinaryRadical 2 0 (fun i ↦ d (e i))).toSubmodule ≤
      (quaternionicResidualOrdinaryRadical s m d).toSubmodule.comap (f).toLinearMap := by
    rw [quaternionicResidualOrdinaryRadical_eigenspaces 2 0 (fun i ↦ d (e i))]
    refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    intro Y hY
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    apply Submodule.mem_iSup_of_mem r
    apply Submodule.mem_iSup_of_mem hr
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d, (f) Y⁆ =
      (r : ℂ) • (f) Y
    have he : ⁅(1 : ℂ) ⊗ₜ[ℝ]
        quaternionicResidualSplitElement 2 0 (fun i ↦ d (e i)), Y⁆ =
      (r : ℂ) • Y := Module.End.mem_eigenspace_iff.mp hY
    rw [exchangeAmbientRankTwoHom_bracket_split, he, map_smul]
  exact hle hX

/-- The same original exchange matrix inclusion, now in arbitrary rank. -/
def exchangeAmbientLieHom : exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ g :=
  (f).comp (exchangeOriginalLieHom (Equiv.refl (Fin 2)))

private def matrixZeroBlockLeft (I J : Type*) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] : Matrix I I ℂ →ₗ[ℂ] Matrix (I ⊕ J) (I ⊕ J) ℂ where
  toFun Y := Matrix.fromBlocks Y 0 0 0
  map_add' Y Z := by ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  map_smul' c Y := by ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

private theorem matrixZeroBlockLeft_single (I J : Type*) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (i j : I) (c : ℂ) :
    matrixZeroBlockLeft I J (Matrix.single i j c) =
      Matrix.single (Sum.inl i) (Sum.inl j) c := by
  ext (a | a) (b | b) <;> simp [matrixZeroBlockLeft, Matrix.fromBlocks, Matrix.single_apply]

private def ambientExchangePositiveMatrix :
    exchangeMatrix (Fin 2) →ₗ[ℂ] Matrix A A ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ E).toLinearMap.comp
    ((matrixZeroBlockLeft L C).comp
      (Matrix.reindexAlgEquiv ℂ ℂ (exchangeOriginalPositiveIndices (Equiv.refl (Fin 2)))).toLinearMap)

private def compactExchangeLineMatrix :
    exchangeMatrix (Fin 2) →ₗ[ℂ] Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ :=
  (symplecticCoordinateReindex («S» := ℂ) (exchangePlaneIndexEquiv e)).toLinearMap.comp
    ((quaternionicCompactBlockCoordinates (Fin 2) (ExchangePlaneComplement e)).symm.toLinearMap.comp
      (matrixZeroBlockLeft ExchangeIndex (ExchangePlaneComplement e ⊕ ExchangePlaneComplement e)))

private theorem ambientExchangePositiveMatrix_compact (Y : exchangeMatrix (Fin 2)) :
    ambientExchangePositiveMatrix s m e Y =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0
        (compactExchangeLineMatrix s e Y) := by
  let R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ →ₗ[ℂ] Matrix A A ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumComm (Fin s ⊕ Fin s) (Fin m))).toLinearMap.comp
      (matrixZeroBlockLeft (Fin s ⊕ Fin s) (Fin m))
  let F := ambientExchangePositiveMatrix s m e
  let G := R.comp (compactExchangeLineMatrix s e)
  have hEleft (a : L) : E (Sum.inl a) = ι a := by
    simp [exchangeAmbientPositiveEquiv, Equiv.sumCompl_apply_inl]
  have hr {I J : Type} [Fintype I] [DecidableEq I]
      [Fintype J] [DecidableEq J] (perm : I ≃ J) (i j : I) (c : ℂ) :
      (Matrix.reindexAlgEquiv ℂ ℂ perm) (Matrix.single i j c) =
        Matrix.single (perm i) (perm j) c := by
    change (Matrix.single i j c).submatrix perm.symm perm.symm = _
    exact Matrix.submatrix_single_equiv perm.symm perm.symm i j c
  have hsingle (i j : ExchangeIndex) (c : ℂ) :
      F (Matrix.single i j c) = G (Matrix.single i j c) := by
    change (Matrix.reindexAlgEquiv ℂ ℂ E)
        (matrixZeroBlockLeft L C
          ((Matrix.reindexAlgEquiv ℂ ℂ
            (exchangeOriginalPositiveIndices (Equiv.refl (Fin 2)))) (Matrix.single i j c))) =
      (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumComm (Fin s ⊕ Fin s) (Fin m)))
        (matrixZeroBlockLeft (Fin s ⊕ Fin s) (Fin m)
          ((Matrix.reindexAlgEquiv ℂ ℂ
            (Equiv.sumCongr (exchangePlaneIndexEquiv e) (exchangePlaneIndexEquiv e)))
            ((Matrix.reindexAlgEquiv ℂ ℂ
              (Equiv.sumSumSumComm (Fin 2) (ExchangePlaneComplement e)
                (Fin 2) (ExchangePlaneComplement e)).symm)
              (matrixZeroBlockLeft ExchangeIndex
                (ExchangePlaneComplement e ⊕ ExchangePlaneComplement e) (Matrix.single i j c)))))
    simp only [hr, matrixZeroBlockLeft_single, hEleft]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [exchangeOriginalPositiveIndices, exchangeAmbientPositiveEmbedding,
        exchangePlaneIndexEquiv_left, Equiv.sumSumSumComm,
        Equiv.sumAssoc, Equiv.sumComm, Function.comp_def]
  have hFG : F Y = G Y := by
    calc
      F Y = F (∑ i : ExchangeIndex, ∑ j : ExchangeIndex, Matrix.single i j (Y i j)) :=
        congrArg F (Matrix.matrix_eq_sum_single Y)
      _ = G (∑ i : ExchangeIndex, ∑ j : ExchangeIndex, Matrix.single i j (Y i j)) := by
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hsingle i j _
      _ = G Y := congrArg G (Matrix.matrix_eq_sum_single Y).symm
  calc
    F Y = G Y := hFG
    _ = _ := by ext (i | i) (j | j) <;> rfl

private theorem ambientBlocks_levi (Y : Matrix L L ℂ) :
    (B) (SectionFour.symplecticLevi Y, 0) =
      SectionFour.symplecticLevi
        ((Matrix.reindexAlgEquiv ℂ ℂ E) (Matrix.fromBlocks Y 0 0 0)) := by
  have hb : quaternionicCompactBlockLieHom L C (SectionFour.symplecticLevi Y, 0) =
      SectionFour.symplecticLevi (Matrix.fromBlocks Y 0 0 0) := by
    apply Subtype.ext
    ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
      simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
        Matrix.reindexAlgEquiv, Matrix.reindex_apply, SectionFour.symplecticLevi,
        SectionFour.symplecticLeviMatrix, Matrix.fromBlocks]
  exact (congrArg (symplecticCoordinateLieEquiv E) hb).trans (by
    apply Subtype.ext
    ext (i | i) (j | j) <;> rfl)

/-- The actual compact tangent of the chosen two-line exchange factor. -/
def exchangeAmbientCompactTangent : exchangeLie →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) :=
  (quaternionicCompactLineTangent s m).comp
    ((exchangePlaneLeviLieHom e).comp
      (LieHom.inl ℂ exchangeLie (LieAlgebra.Symplectic.sp (ExchangePlaneComplement e) ℂ)))

/-- The constructed compact tangent is precisely the restriction of
the same original ambient exchange inclusion used in the normalized action. -/
theorem exchangeAmbientCompactTangent_inclusion (X : exchangeLie) :
    quaternionicCompactOriginalTangentInclusion (s + m) s
      (exchangeAmbientCompactTangent s m e X) = exchangeAmbientLieHom s m e X.val := by
  let F₀ : g ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp A ℂ := (Φ)
  apply F₀.injective
  change (Φ) (quaternionicCompactOriginalTangentInclusion (s + m) s
    (quaternionicCompactLineTangent s m (exchangePlaneLeviLieHom e (X, 0)))) =
      (Φ) ((f) (exchangeOriginalLieHom (Equiv.refl (Fin 2)) X.val))
  rw [quaternionicCompactLineTangent_canonical,
    exchangeAmbientRankTwoHom_coordinates, exchangeOriginalLieHom_coordinates,
    ambientBlocks_levi]
  apply congrArg SectionFour.symplecticLevi
  change Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0
      (compactExchangeLineMatrix s e X.val) = ambientExchangePositiveMatrix s m e X.val
  exact (ambientExchangePositiveMatrix_compact s m e X.val).symm

/-- Restriction of an original rational compact action through the
constructed compact exchange tangent. -/
def exchangeAmbientCompactAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V) :
    exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := c
  (ClassicalFPP.RationalComodule.lieAction V).comp (exchangeAmbientCompactTangent s m e)

/-- Every original rational compact map intertwines the exchange
action by the established differential identity and the constructed
tangent comparison, without an additional infinitesimal hypothesis. -/
theorem exchangeAmbientCompactMap_intertwines
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V]
    (S : Representations (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates)
    (j : letI := S.coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V S.V)
    (X : exchangeLie) (v : V) :
    S.action (exchangeAmbientLieHom s m e X.val) (j v) =
      j (TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (exchangeAmbientCompactTangent s m e X)) v) := by
  letI := S.coaction
  have hd := LinearMap.congr_fun (S.differential (exchangeAmbientCompactTangent s m e X)) (j v)
  exact (congrArg (fun Y : g ↦ S.action Y (j v))
    (exchangeAmbientCompactTangent_inclusion s m e X).symm).trans
      (hd.trans (ClassicalFPP.RationalComodule.differential_natural
        (exchangeAmbientCompactTangent s m e X) j v))

/-- The two original split parameters, extended by zero on every other line. -/
def exchangeAmbientSplitParameters (a : Fin 2 → ℝ) : Fin s → ℝ :=
  ∑ i : Fin 2, Pi.single (e i) (a i)

theorem exchangeAmbientSplitParameters_apply (a : Fin 2 → ℝ) (i : Fin 2) :
    exchangeAmbientSplitParameters s e a (e i) = a i := by
  classical
  simp [exchangeAmbientSplitParameters, Pi.single_apply, e.injective.eq_iff]

theorem exchangeAmbientSplitParameters_outside (a : Fin 2 → ℝ) (i : Fin s)
    (hi : i ∉ Set.range e) : exchangeAmbientSplitParameters s e a i = 0 := by
  classical
  have hn (j : Fin 2) : e j ≠ i := fun h ↦ hi ⟨j, h⟩
  simp [exchangeAmbientSplitParameters, Pi.single_apply, hn]

/-- The full exchange diagonal family has its literal original split
parameters, extended by zero; all complementary parameters are retained. -/
theorem exchangeAmbientLieHom_split (a : Fin 2 → ℝ) :
    exchangeAmbientLieHom s m e
      (Matrix.diagonal (Sum.elim (fun i ↦ (a i : ℂ)) (fun i ↦ (a i : ℂ)))) =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
        (exchangeAmbientSplitParameters s e a) := by
  change (f) (exchangeOriginalLieHom (Equiv.refl (Fin 2)) _) = _
  exact (congrArg (fun X : g₂ ↦ (f) X)
    (exchangeOriginalLieHom_split (Equiv.refl (Fin 2)) a)).trans (by
      simpa only [exchangeAmbientSplitParameters_apply] using
        exchangeAmbientRankTwoHom_split s m e (exchangeAmbientSplitParameters s e a)
          (exchangeAmbientSplitParameters_outside s e a))

theorem exchangeAmbientLieHom_upper_mem_parabolic (d : Fin s → ℝ)
    (horder : Antitone (fun i ↦ d (e i))) (Y : exchangeUpperParabolic) :
    exchangeAmbientLieHom s m e Y.val ∈ quaternionicResidualOrdinaryParabolic s m d :=
  exchangeAmbientRankTwoHom_parabolic s m e d _
    (exchangeOriginalLieHom_upper_mem_parabolic (Equiv.refl (Fin 2))
      (fun i ↦ d (e i)) horder Y)

theorem exchangeAmbientLieHom_nil_mem_radical (d : Fin s → ℝ)
    (horder : StrictAnti (fun i ↦ d (e i))) (Y : exchangeUpperNilradical) :
    exchangeAmbientLieHom s m e Y.val ∈ quaternionicResidualOrdinaryRadical s m d :=
  exchangeAmbientRankTwoHom_radical s m e d _
    (exchangeOriginalLieHom_nil_mem_radical (Equiv.refl (Fin 2))
      (fun i ↦ d (e i)) horder Y)


end ClassicalFPP.SectionFive
