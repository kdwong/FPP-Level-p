import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourLemma47CompactProductPoint
import ClassicalFPP.SectionFourTrivialPrescribedEndStages
import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks
import ClassicalFPP.SectionFourTrivialWallCompactPoints

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "A" => compactSymplecticCoordinateAlgebra n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "P" => lemma47SplitLeviPair x

/-- The active block consists of the residual coordinates and the
specified moving line. The equivalence puts that line last. -/
def prescribedEndActiveEquiv {r : ℕ} (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1)) (q : Fin b) :
    Fin (m + 1) ≃ {i : Fin (r + 1) //
      (ComplementaryRootSignature.endBlockMap (.inr (.inr q)) ∘
        lemma47ProductBlockLabel (n := r) e) i = none} := by
  let f := prescribedEndAxes e q
  let label := ComplementaryRootSignature.endBlockMap (.inr (.inr q)) ∘
    lemma47ProductBlockLabel (n := r) e
  have h (i : Fin (m + 1)) : label (f i) = none := by
    induction i using Fin.lastCases
    case last =>
      rw [show f (Fin.last m) = e (.inr ⟨.inr (.inr q), 0⟩) from prescribedEndFrame_line e q]
      simp [label, lemma47ProductBlockLabel, ComplementaryRootSignature.endBlockMap,
        splitEndWallLabels]
    case cast i =>
      rw [show f i.castSucc = e (.inl i) from prescribedEndFrame_residual e q i]
      simp [label, lemma47ProductBlockLabel, ComplementaryRootSignature.endBlockMap]
  refine Equiv.ofBijective (fun i ↦ ⟨f i,h i⟩) ⟨fun i j hij ↦ f.injective (congrArg Subtype.val hij),?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨u,rfl⟩ := e.surjective i
  rcases u with u | ⟨p,u⟩
  · exact ⟨u.castSucc,Subtype.ext (prescribedEndFrame_residual e q u)⟩
  · have hp : p = (.inr (.inr q) : J) := by
      exact (splitEndWallLabels_eq_none (.inr (.inr q)) p).mp
        (by simpa [label,lemma47ProductBlockLabel,ComplementaryRootSignature.endBlockMap] using hi)
    subst p
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    exact ⟨Fin.last m,Subtype.ext (prescribedEndFrame_line e q)⟩

/-- The isotropic coordinate change for the other planes fixes each
end axis and its coordinate functional. -/
theorem prescribedEndFrame_isotropic_fixed (i : Fin (m + 1)) :
    let g := lemma47CompactIsotropicFrame e
    let a := prescribedEndAxes e q i
    (∀ j, g.val j a = (1 : Matrix (Fin n) (Fin n) ℂ) j a) ∧
    (∀ j, (g⁻¹).val a j = (1 : Matrix (Fin n) (Fin n) ℂ) a j) := by
  intro g a
  induction i using Fin.lastCases
  case last =>
    have ha : a = e (.inr ⟨.inr (.inr q),0⟩) :=
      prescribedEndFrame_line e q
    rw [ha]
    constructor <;> intro j <;> obtain ⟨u,rfl⟩ := e.surjective j <;> rcases u with u | ⟨p,u⟩
    all_goals
      try solve
        | simp [g, lemma47CompactIsotropicFrame, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    all_goals
      by_cases hp : p = (.inr (.inr q) : J)
      · subst p
        have hu : u = 0 := Subsingleton.elim _ _
        subst u
        simp [g, lemma47CompactIsotropicFrame, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.blockDiagonal'_apply, Matrix.one_apply,
          lemma47CompactFrameBlock, lemma47CompactFrameBlockInverse]
      · simp [g, lemma47CompactIsotropicFrame, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.blockDiagonal'_apply, Matrix.one_apply, e.injective.eq_iff, hp, Ne.symm hp]
  case cast i =>
    have ha : a = e (.inl i) := prescribedEndFrame_residual e q i
    rw [ha]
    constructor <;> intro j <;> obtain ⟨u,rfl⟩ := e.surjective j <;> rcases u with u | ⟨p,u⟩
    all_goals
      simp [g,lemma47CompactIsotropicFrame,Matrix.reindex_apply,Matrix.submatrix_apply,
        Matrix.one_apply,e.injective.eq_iff]

/-- Conjugation into the isotropic frame preserves the entire active
end submatrix. -/
theorem prescribedEndFrame_submatrix_conjugation (X : Matrix (Fin n) (Fin n) ℂ) :
    let g := lemma47CompactIsotropicFrame e
    let a := prescribedEndAxes e q
    ((g⁻¹).val * X * g.val).submatrix a a = X.submatrix a a := by
  intro g a
  ext i j
  let G : Matrix (Fin n) (Fin n) ℂ := g.val
  let Ginv : Matrix (Fin n) (Fin n) ℂ := (g⁻¹).val
  change (Ginv * X * G) (a i) (a j) = X (a i) (a j)
  have hr (l : Fin n) : Ginv (a i) l = (1 : Matrix (Fin n) (Fin n) ℂ) (a i) l :=
    (prescribedEndFrame_isotropic_fixed e q i).2 l
  have hc (l : Fin n) : G l (a j) = (1 : Matrix (Fin n) (Fin n) ℂ) l (a j) :=
    (prescribedEndFrame_isotropic_fixed e q j).1 l
  simp only [Matrix.mul_apply, hr, hc, Matrix.one_apply, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Extension by identity off the end block commutes with the
isotropic frame. -/
theorem prescribedEndFrame_conj_insert
    {V : Type} [Fintype V] [DecidableEq V]
    (F : Fin (m + 1) ⊕ V ≃ Fin n)
    (hF : ∀ i, F (.inl i) = prescribedEndAxes e q i)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    let g := lemma47CompactIsotropicFrame e
    let E := Matrix.reindexAlgEquiv ℂ ℂ F
    let blockMatrix := E (Matrix.fromBlocks X 0 0 (1 : Matrix V V ℂ))
    (g⁻¹).val * blockMatrix * g.val = blockMatrix := by
  intro g E blockMatrix
  have hcol (i : Fin (m + 1)) (j : Fin n) :
      g.val j (F (.inl i)) = (1 : Matrix (Fin n) (Fin n) ℂ) j (F (.inl i)) := by
    rw [hF]
    exact (prescribedEndFrame_isotropic_fixed e q i).1 j
  have hinv (i : Fin (m + 1)) (j : Fin n) :
      (g⁻¹).val (F (.inl i)) j = (1 : Matrix (Fin n) (Fin n) ℂ) (F (.inl i)) j := by
    rw [hF]
    exact (prescribedEndFrame_isotropic_fixed e q i).2 j
  have hrow (i : Fin (m + 1)) (j : Fin n) :
      g.val (F (.inl i)) j = (1 : Matrix (Fin n) (Fin n) ℂ) (F (.inl i)) j := by
    have h := congrFun (congrFun g.inv_mul (F (.inl i))) j
    change (∑ t, (g⁻¹).val (F (.inl i)) t * g.val t j) = _ at h
    simp_rw [hinv i] at h
    simpa [Matrix.one_apply] using h
  let g₁ := (E.symm g.val).toBlocks₂₂
  have hg : E.symm g.val = Matrix.fromBlocks
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0 g₁ := by
    ext (i | i) (j | j)
    · change g.val (F (.inl i)) (F (.inl j)) = (1 : Matrix (Fin (m + 1)) _ ℂ) i j
      rw [hcol]
      simp [Matrix.one_apply,F.injective.eq_iff]
    · change g.val (F (.inl i)) (F (.inr j)) = 0
      rw [hrow,Matrix.one_apply_ne (fun h ↦ Sum.inl_ne_inr (F.injective h))]
    · change g.val (F (.inr i)) (F (.inl j)) = 0
      rw [hcol,Matrix.one_apply_ne (fun h ↦ Sum.inr_ne_inl (F.injective h))]
    · rfl
  apply E.symm.injective
  have hblock : E.symm blockMatrix = Matrix.fromBlocks X 0 0 (1 : Matrix V V ℂ) :=
    E.symm_apply_apply _
  rw [map_mul, map_mul, hblock]
  have hcomm : Commute (E.symm g.val) (Matrix.fromBlocks X 0 0 (1 : Matrix V V ℂ)) := by
    rw [hg]
    change Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _ =
      Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    simp [Matrix.fromBlocks_multiply]
  rw [Matrix.mul_assoc,← hcomm.eq,← Matrix.mul_assoc,← map_mul,g.inv_mul,map_one,Matrix.one_mul]

end ClassicalFPP.SectionFour
