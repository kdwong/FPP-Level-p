import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberEquiv
import ClassicalFPP.SectionFourCentralComplexSplitCentralizer

/-! General linear Lie algebra factors of the actual central ordinary Levi. -/

noncomputable section

open Matrix LieAlgebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => OrdinaryInduction.SRV.elementCentralizer
  (centralRegularComplexSplit s hs)
local notation "C" => centralCommonCoordinates s hs
local notation "Idx" => Fin n ⊕ Fin n
local notation "W" => Matrix.diagonal
  (fun i : Idx ↦ algebraMap ℝ ℂ (centralRegularSplitWeights s hs i))

private theorem centralOrdinarySplit_coordinates :
    ((C) (centralRegularComplexSplit s hs)).val = W := by
  rw [centralRegularComplexSplit, centralRegularRealSplit,
    centralCommonCoordinates_realSplit]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [centralRegularSplitWeights, centralRegularSplitFunction,
      Matrix.diagonal_apply]

theorem centralOrdinaryLevi_mem_iff_coordinates_commute (X : g) :
    X ∈ L ↔ Commute ((C) X).val W := by
  change ⁅centralRegularComplexSplit s hs, X⁆ = 0 ↔ _
  constructor
  · intro h
    have he := congrArg (fun Y : g ↦ ((C) Y).val) h
    rw [LieEquiv.map_lie, map_zero] at he
    change ((C) (centralRegularComplexSplit s hs)).val * ((C) X).val -
      ((C) X).val * ((C) (centralRegularComplexSplit s hs)).val = 0 at he
    rw [centralOrdinarySplit_coordinates] at he
    exact (sub_eq_zero.mp he).symm
  · intro h
    apply (C).injective
    apply Subtype.ext
    change ((C) ⁅centralRegularComplexSplit s hs, X⁆).val = ((C) (0 : g)).val
    rw [LieEquiv.map_lie, map_zero]
    change ((C) (centralRegularComplexSplit s hs)).val * ((C) X).val -
      ((C) X).val * ((C) (centralRegularComplexSplit s hs)).val = 0
    rw [centralOrdinarySplit_coordinates]
    exact sub_eq_zero.mpr h.eq.symm

/-- An element of the actual ordinary Levi is determined by its
positive mixed-Cartan block. -/
theorem centralOrdinaryLevi_coordinates_eq_Levi (X : L) :
    (C) X.val = symplecticLevi ((C) X.val).val.toBlocks₁₁ := by
  have hc := (centralOrdinaryLevi_mem_iff_coordinates_commute s hs X.val).mp X.property
  have hD : Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights
      (R := ℂ) (centralRegularSplitCoefficient s hs)) = W := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [OrdinaryInduction.splitDiagonalWeights, centralRegularSplitWeights,
        Matrix.diagonal_apply, map_neg]
  have hz := OrdinaryInduction.split_compact_off_diagonal_zero
    (centralRegularSplitCoefficient s hs) (centralRegularSplitCoefficient_pos s hs)
    ((C) X.val).val (by simpa only [hD] using hc.eq)
  exact symplectic_compact_eq_Levi _ hz

/-- The positive block of an ordinary-Levi element has no entries
between distinct actual split-axis fibers. -/
theorem centralOrdinaryLevi_positive_fiber_support (X : L)
    (i j : Fin n) (hij : centralSplitAxis s hs i ≠ centralSplitAxis s hs j) :
    ((C) X.val).val.toBlocks₁₁ i j = 0 := by
  have hc := (centralOrdinaryLevi_mem_iff_coordinates_commute s hs X.val).mp X.property
  apply (commute_realDiagonal_iff_support (centralRegularSplitWeights s hs)
    ((C) X.val).val).mp hc (.inl i) (.inl j)
  change centralRegularSplitCoefficient s hs i ≠ centralRegularSplitCoefficient s hs j
  exact fun he ↦ hij ((centralRegularSplitCoefficient_eq_iff s hs i j).mp he)

/-- The complex general linear Lie algebras on the actual split-axis fibers. -/
abbrev centralOrdinaryFiberLieAlgebras :=
  ∀ q : Fin (n - s), Matrix {i : Fin n // centralSplitAxis s hs i = q}
    {i : Fin n // centralSplitAxis s hs i = q} ℂ

def centralOrdinaryFiberMatrixLieHom :
    centralOrdinaryFiberLieAlgebras s hs →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ where
  toFun := centralOrdinaryCompactFiberAssembly s hs
  map_add' F G := by
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' (F + G)) = _
    rw [Matrix.blockDiagonal'_add, map_add]
    rfl
  map_smul' z F := by
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.blockDiagonal' (z • F)) = _
    rw [Matrix.blockDiagonal'_smul, map_smul]
    rfl
  map_lie' {F G} := by
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change (Matrix.reindexRingEquiv ℂ e)
        (Matrix.blockDiagonal' (F * G - G * F)) =
      (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' F) *
        (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' G) -
      (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' G) *
        (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' F)
    rw [Matrix.blockDiagonal'_sub]
    change (Matrix.reindexRingEquiv ℂ e)
        (Matrix.blockDiagonal' (fun q ↦ F q * G q) -
          Matrix.blockDiagonal' (fun q ↦ G q * F q)) = _
    rw [Matrix.blockDiagonal'_mul,
      Matrix.blockDiagonal'_mul, map_sub, map_mul, map_mul]

private def centralOrdinaryFiberAmbientLieHom :
    centralOrdinaryFiberLieAlgebras s hs →ₗ⁅ℂ⁆ g :=
  (C).symm.toLieHom.comp (symplecticLevi.comp
    (centralOrdinaryFiberMatrixLieHom s hs))

private theorem centralOrdinaryFiberAmbientLieHom_mem
    (F : centralOrdinaryFiberLieAlgebras s hs) :
    centralOrdinaryFiberAmbientLieHom s hs F ∈ L := by
  apply (centralOrdinaryLevi_mem_iff_coordinates_commute s hs _).mpr
  change Commute ((C) ((C).symm
    (symplecticLevi (centralOrdinaryCompactFiberAssembly s hs F)))).val W
  rw [LieEquiv.apply_symm_apply]
  let A := centralOrdinaryCompactFiberAssembly s hs F
  have hsupp := (commute_realDiagonal_iff_support
    (centralRegularSplitCoefficient s hs) A).mp
      (centralOrdinaryCompactFiberAssembly_commute_split s hs F)
  apply (commute_realDiagonal_iff_support
    (centralRegularSplitWeights s hs) (symplecticLevi A).val).mpr
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · exact hsupp i j hij
  · rfl
  · rfl
  · change -A j i = 0
    rw [hsupp j i, neg_zero]
    intro heq
    exact hij (congrArg Neg.neg heq.symm)

/-- Assembly of the general linear factors inside the actual
centralizer of the real split element. -/
def centralOrdinaryLeviFiberLieHom :
    centralOrdinaryFiberLieAlgebras s hs →ₗ⁅ℂ⁆ L where
  toFun F := ⟨centralOrdinaryFiberAmbientLieHom s hs F,
    centralOrdinaryFiberAmbientLieHom_mem s hs F⟩
  map_add' F G := Subtype.ext ((centralOrdinaryFiberAmbientLieHom s hs).map_add F G)
  map_smul' z F := Subtype.ext ((centralOrdinaryFiberAmbientLieHom s hs).map_smul z F)
  map_lie' {F G} := Subtype.ext ((centralOrdinaryFiberAmbientLieHom s hs).map_lie F G)

theorem centralOrdinaryLeviFiberLieHom_coordinates
    (F : centralOrdinaryFiberLieAlgebras s hs) :
    (C) (centralOrdinaryLeviFiberLieHom s hs F).val =
      symplecticLevi (centralOrdinaryCompactFiberAssembly s hs F) :=
  (C).apply_symm_apply _

theorem centralOrdinaryLeviFiberLieHom_bijective :
    Function.Bijective (centralOrdinaryLeviFiberLieHom s hs) := by
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  constructor
  · intro F G hFG
    have h := congrArg (fun X : L ↦ ((C) X.val).val.toBlocks₁₁) hFG
    rw [centralOrdinaryLeviFiberLieHom_coordinates,
      centralOrdinaryLeviFiberLieHom_coordinates] at h
    change centralOrdinaryCompactFiberAssembly s hs F =
      centralOrdinaryCompactFiberAssembly s hs G at h
    have he := congrArg (Matrix.reindex e e) h
    change Matrix.reindex e e (Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' F)) =
      Matrix.reindex e e (Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' G)) at he
    have he' : Matrix.blockDiagonal' F = Matrix.blockDiagonal' G :=
      ((Matrix.reindex e e).apply_symm_apply _).symm.trans
        (he.trans ((Matrix.reindex e e).apply_symm_apply _))
    exact Matrix.blockDiagonal'_injective he'
  · intro X
    let A := ((C) X.val).val.toBlocks₁₁
    let B := Matrix.reindex e e A
    let F := Matrix.blockDiag' B
    have hB : B = Matrix.blockDiagonal' F :=
      matrix_reindex_eq_blockDiagonal_of_fiber_support (centralSplitAxis s hs) A
        (centralOrdinaryLevi_positive_fiber_support s hs X)
    have hA : centralOrdinaryCompactFiberAssembly s hs F = A := by
      apply (Matrix.reindex e e).injective
      change Matrix.reindex e e
        (Matrix.reindex e.symm e.symm (Matrix.blockDiagonal' F)) = B
      exact ((Matrix.reindex e e).apply_symm_apply _).trans hB.symm
    refine ⟨F, ?_⟩
    apply Subtype.ext
    apply (C).injective
    change (C) (centralOrdinaryLeviFiberLieHom s hs F).val = (C) X.val
    rw [centralOrdinaryLeviFiberLieHom_coordinates, hA]
    exact (centralOrdinaryLevi_coordinates_eq_Levi s hs X).symm

/-- The full ordinary Levi has one general linear Lie algebra on each
actual split-axis fiber. The fiber dimensions are two for the paired
axes and one for the unpaired axes. -/
def centralOrdinaryLeviFiberLieEquiv :
    centralOrdinaryFiberLieAlgebras s hs ≃ₗ⁅ℂ⁆ L :=
  LieEquiv.ofBijective (centralOrdinaryLeviFiberLieHom s hs)
    (centralOrdinaryLeviFiberLieHom_bijective s hs)

end ClassicalFPP.SectionFour
