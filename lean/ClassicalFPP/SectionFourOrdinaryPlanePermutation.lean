import ClassicalFPP.SectionFourCentralResidualCompactFrame
import ClassicalFPP.SectionFourCentralCommonRootMatrix
import ClassicalFPP.SectionFourCompactPointsEquivalence
import ClassicalFPP.SectionFourCompactOriginalAdjoint
import ClassicalFPP.SectionFourOrdinaryQuotientCharacter
import ClassicalFPP.SectionFourOrdinaryPlanePositiveSystem
import ClassicalFPP.RationalTensorMaps
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Compact reflections of the paired axes in the common Cartan. -/

noncomputable section

set_option maxErrors 1

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s : ℕ} (hs : 2 * s ≤ n)

private def planeSelected (ε : Fin s → Bool) (q : Fin (n - s)) : Bool :=
  if h : q.val < s then !(ε ⟨q.val, h⟩) else false

private def permutePlaneAxis (ε : Fin s → Bool) (i : Fin n) : Fin n :=
  if planeSelected ε (centralSplitAxis s hs i) then centralPairedAxes s hs i else i

private theorem permutePlaneAxis_preserves_splitAxis (ε : Fin s → Bool) (i : Fin n) :
    centralSplitAxis s hs (permutePlaneAxis hs ε i) = centralSplitAxis s hs i := by
  unfold permutePlaneAxis
  split
  · exact centralSplitAxis_paired s hs i
  · rfl

private theorem permutePlaneAxis_involutive (ε : Fin s → Bool) :
    Function.Involutive (permutePlaneAxis hs ε) := by
  intro i
  change (if planeSelected ε (centralSplitAxis s hs (permutePlaneAxis hs ε i))
    then centralPairedAxes s hs (permutePlaneAxis hs ε i) else permutePlaneAxis hs ε i) = i
  rw [permutePlaneAxis_preserves_splitAxis]
  by_cases h : planeSelected ε (centralSplitAxis s hs i) = true
  · rw [if_pos h, permutePlaneAxis, if_pos h]
    exact (centralPairedAxes s hs).left_inv i
  · rw [if_neg h, permutePlaneAxis, if_neg h]

/-- Relative to the all-positive orientation, swap precisely the
axes of each plane assigned negative orientation. -/
def centralOrdinaryPlanePermutation (ε : Fin s → Bool) : Equiv.Perm (Fin n) where
  toFun := permutePlaneAxis hs ε
  invFun := permutePlaneAxis hs ε
  left_inv := permutePlaneAxis_involutive hs ε
  right_inv := permutePlaneAxis_involutive hs ε

theorem centralOrdinaryPlanePermutation_splitAxis (ε : Fin s → Bool) (i : Fin n) :
    centralSplitAxis s hs (centralOrdinaryPlanePermutation hs ε i) = centralSplitAxis s hs i :=
  permutePlaneAxis_preserves_splitAxis hs ε i

theorem centralOrdinaryPlanePermutation_eq_or_paired (ε : Fin s → Bool) (i : Fin n) :
    centralOrdinaryPlanePermutation hs ε i = i ∨
      centralOrdinaryPlanePermutation hs ε i = centralPairedAxes s hs i := by
  change permutePlaneAxis hs ε i = _ ∨ permutePlaneAxis hs ε i = _
  unfold permutePlaneAxis
  split <;> simp

theorem centralOrdinaryPlanePermutation_commutes (ε : Fin s → Bool) :
    Function.Commute (centralOrdinaryPlanePermutation hs ε) (centralPairedAxes s hs) := by
  intro i
  change (if planeSelected ε (centralSplitAxis s hs (centralPairedAxes s hs i)) then
    centralPairedAxes s hs (centralPairedAxes s hs i) else centralPairedAxes s hs i) =
    centralPairedAxes s hs (if planeSelected ε (centralSplitAxis s hs i) then
      centralPairedAxes s hs i else i)
  rw [centralSplitAxis_paired]
  split <;> rfl

local notation "σ" => centralOrdinaryPlanePermutation hs
local notation "P" => centralPairedMatrix s hs
local notation "K" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => originalSymplecticCartanPair n
local notation "Idx" => Fin n ⊕ Fin n

private def planePermutationMatrix (ε : Fin s → Bool) : Matrix Idx Idx ℂ :=
  Matrix.fromBlocks ((σ ε).permMatrix ℂ) 0 0 ((σ ε).permMatrix ℂ)

private theorem planePermutationMatrix_transpose (ε : Fin s → Bool) :
    (planePermutationMatrix hs ε).transpose = planePermutationMatrix hs ε := by
  simp only [planePermutationMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_permMatrix]
  rfl

private theorem planePermutationMatrix_square (ε : Fin s → Bool) :
    planePermutationMatrix hs ε * planePermutationMatrix hs ε = 1 := by
  have he : (σ ε)⁻¹ = σ ε := rfl
  have h : (σ ε).permMatrix ℂ * (σ ε).permMatrix ℂ = 1 := by
    nth_rw 1 [← he]
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  simp only [planePermutationMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, h, Matrix.fromBlocks_one]

private theorem planePermutationMatrix_symplectic (ε : Fin s → Bool) :
    planePermutationMatrix hs ε ∈ Matrix.symplecticGroup (Fin n) ℂ := by
  have h : ((σ ε).permMatrix ℂ).transpose * (σ ε).permMatrix ℂ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  rw [_root_.SymplecticGroup.mem_iff']
  simp [planePermutationMatrix, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    h, Matrix.mul_neg, Matrix.neg_mul]
  simpa only [Matrix.transpose_permMatrix] using h

/-- The actual compact point implementing the plane reflections. -/
def centralOrdinaryPlanePermutationPoint (ε : Fin s → Bool) : A →ₐ[ℂ] ℂ :=
  compactComplexCoordinateEval n (planePermutationMatrix hs ε) (planePermutationMatrix_symplectic hs ε)
    (by rw [planePermutationMatrix_transpose, planePermutationMatrix_square])

private theorem planePermutationPoint_matrix (ε : Fin s → Bool) :
    (compactSymplecticDefiningPoints n (toConv (centralOrdinaryPlanePermutationPoint hs ε))).val.val =
      planePermutationMatrix hs ε := by
  rw [compactSymplecticDefiningPoints_matrix]
  exact compactComplexCoordinateEval_matrix n _ _ _

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

/-- The adjoint automorphism of the original ambient Lie algebra at
the specified compact point. -/
def centralOrdinaryPlanePermutationAdjoint (ε : Fin s → Bool) : g ≃ₗ⁅ℂ⁆ g :=
  atPointLieEquiv (centralOrdinaryPlanePermutationPoint hs ε) (G).adjoint (G).preservesBracket

/-- In the common Cartan coordinates the actual compact reflection
acts by the same repeated permutation in the two symplectic halves. -/
theorem centralOrdinaryPlanePermutationAdjoint_matrix (ε : Fin s → Bool) (X : g) :
    let D := planePermutationMatrix hs ε
    let C := centralCommonCoordinates s hs
    (C (centralOrdinaryPlanePermutationAdjoint hs ε X)).val = D * (C X).val * D := by
  intro D C
  let p := toConv (centralOrdinaryPlanePermutationPoint hs ε)
  let S := MixedCartanCoordinates.element (P)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)
  let A₀ := (σ ε).permMatrix ℂ
  have hP : (P).map (algebraMap ℝ ℂ) = (centralPairedAxes s hs).permMatrix ℂ := by
    ext i j
    by_cases hij : centralPairedAxes s hs i = j <;>
      simp [centralPairedMatrix_entry, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hij]
  have hσ : σ ε * centralPairedAxes s hs = centralPairedAxes s hs * σ ε :=
    Equiv.ext (centralOrdinaryPlanePermutation_commutes hs ε)
  have hPA : (P).map (algebraMap ℝ ℂ) * A₀ = A₀ * (P).map (algebraMap ℝ ℂ) := by
    rw [hP, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, hσ]
  have h₁ := repeatBlock_commute_realMixedChange (P) A₀ hPA
  have h₂ := repeatBlock_commute_phaseChange ((P).map (algebraMap ℝ ℂ)) A₀ hPA
  have hSD : S.val * D = D * S.val := by
    change S.val * Matrix.fromBlocks A₀ 0 0 A₀ = Matrix.fromBlocks A₀ 0 0 A₀ * S.val
    rw [MixedCartanCoordinates.element_matrix, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁,
      Matrix.mul_assoc]
  have hi : (S⁻¹).val * S.val = 1 := congrArg Subtype.val (inv_mul_cancel S)
  have hc : S.val * (S⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel S)
  have hDi : (S⁻¹).val * D = D * (S⁻¹).val := by
    calc
      _ = (S⁻¹).val * D * (S.val * (S⁻¹).val) := by rw [hc, mul_one]
      _ = (S⁻¹).val * (D * S.val) * (S⁻¹).val := by simp only [mul_assoc]
      _ = D * (S⁻¹).val := by rw [← hSD, ← mul_assoc, hi, one_mul]
  have hp : (compactSymplecticDefiningPoints n p).val.val = D := planePermutationPoint_matrix hs ε
  have hp' : (compactSymplecticDefiningPoints n p⁻¹).val.val = D := by
    have hm : (compactSymplecticDefiningPoints n p⁻¹).val.val * D = 1 := by
      rw [← hp]
      have hmp : compactSymplecticDefiningPoints n p⁻¹ * compactSymplecticDefiningPoints n p = 1 := by
        exact ((compactSymplecticDefiningPoints n).map_mul p⁻¹ p).symm.trans
          ((congrArg (compactSymplecticDefiningPoints n) (inv_mul_cancel p)).trans
            (map_one (compactSymplecticDefiningPoints n)))
      exact congrArg (fun x : symplecticComplexCompact (I := Fin n) ↦ x.val.val) hmp
    calc
      _ = (compactSymplecticDefiningPoints n p⁻¹).val.val * (D * D) := by
        rw [planePermutationMatrix_square hs ε, mul_one]
      _ = D := by rw [← mul_assoc, hm, one_mul]
  rw [centralCommonCoordinates_matrix]
  have hX : (symplecticComplexification (centralOrdinaryPlanePermutationAdjoint hs ε X)).val =
      D * (symplecticComplexification X).val * D := by
    dsimp only [centralOrdinaryPlanePermutationAdjoint]
    rw [atPointLieEquiv_apply, compactOriginalAdjoint_atPoint, hp, hp']
  rw [hX, centralCommonCoordinates_matrix]
  change (S⁻¹).val * (D * (symplecticComplexification X).val * D) * S.val =
    D * ((S⁻¹).val * (symplecticComplexification X).val * S.val) * D
  calc
    _ = ((S⁻¹).val * D) * (symplecticComplexification X).val * (D * S.val) := by
      simp only [mul_assoc]
    _ = _ := by rw [hDi, ← hSD]; simp only [mul_assoc]

local notation "h" => centralCommonCartan s hs

private theorem commonCartan_diagonal_matrix (H : h) :
    ((centralCommonCoordinates s hs) H.val).val =
      Matrix.diagonal (nativeSignedDiagonal (centralCommonCartanCoordinates s hs H)) := by
  let a := (centralNativeFullCartanEquiv s hs).symm H
  have he := centralNativeFullCartanEquiv_coordinates s hs a
  rw [(centralNativeFullCartanEquiv s hs).apply_symm_apply H] at he
  rw [he]
  exact originalNativeFullCartan_matrix n a

private theorem planePermutation_conjugate_diagonal (ε : Fin s → Bool) (v : Fin n → ℂ) :
    (σ ε).permMatrix ℂ * Matrix.diagonal v * (σ ε).permMatrix ℂ =
      Matrix.diagonal (v ∘ σ ε) := by
  have hinv : (σ ε)⁻¹ = σ ε := rfl
  nth_rw 2 [← hinv]
  ext i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Equiv.Perm.inv_def, Matrix.diagonal_apply, Matrix.submatrix_apply, id_eq,
    Equiv.symm_symm, (σ ε).injective.eq_iff, Function.comp_apply]

private theorem planePermutation_cartan_matrix (ε : Fin s → Bool) (H : h) :
    ((centralCommonCoordinates s hs) (centralOrdinaryPlanePermutationAdjoint hs ε H.val)).val =
      Matrix.diagonal (nativeSignedDiagonal (centralCommonCartanCoordinates s hs H ∘ σ ε)) := by
  rw [centralOrdinaryPlanePermutationAdjoint_matrix, commonCartan_diagonal_matrix]
  let v := centralCommonCartanCoordinates s hs H
  change planePermutationMatrix hs ε * Matrix.diagonal (nativeSignedDiagonal v) *
    planePermutationMatrix hs ε = Matrix.diagonal (nativeSignedDiagonal (v ∘ σ ε))
  rw [← symplecticLevi_diagonal_matrix v, ← symplecticLevi_diagonal_matrix (v ∘ σ ε)]
  change Matrix.fromBlocks ((σ ε).permMatrix ℂ) 0 0 ((σ ε).permMatrix ℂ) *
    Matrix.fromBlocks (Matrix.diagonal v) 0 0 (-(Matrix.diagonal v).transpose) *
    Matrix.fromBlocks ((σ ε).permMatrix ℂ) 0 0 ((σ ε).permMatrix ℂ) =
    Matrix.fromBlocks (Matrix.diagonal (v ∘ σ ε)) 0 0
      (-(Matrix.diagonal (v ∘ σ ε)).transpose)
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, Matrix.diagonal_transpose, Matrix.neg_mul, Matrix.mul_neg,
    planePermutation_conjugate_diagonal, neg_zero]

theorem planePermutationAdjoint_maps_cartan (ε : Fin s → Bool) :
    (h).map (centralOrdinaryPlanePermutationAdjoint hs ε).toLieHom = h := by
  let C := centralCommonCoordinates s hs
  let z := centralCommonCartanCoordinates s hs
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change (C (centralOrdinaryPlanePermutationAdjoint hs ε Y)).val.IsDiag
    rw [planePermutation_cartan_matrix hs ε (⟨Y, hY⟩ : h)]
    exact Matrix.isDiag_diagonal _
  · intro hX
    let H : h := ⟨X, hX⟩
    let Y := z.symm (z H ∘ σ ε)
    refine ⟨Y.val, Y.property, ?_⟩
    apply C.injective
    apply Subtype.ext
    have hh : z Y ∘ σ ε = z H := by
      rw [show z Y = z H ∘ σ ε from z.apply_symm_apply _]
      funext i
      exact congrArg (z H) (permutePlaneAxis_involutive hs ε i)
    change (C (centralOrdinaryPlanePermutationAdjoint hs ε Y.val)).val = (C X).val
    rw [planePermutation_cartan_matrix hs ε Y, hh]
    exact (commonCartan_diagonal_matrix hs H).symm

/-- Restriction of the actual compact adjoint automorphism to the common
Cartan. -/
def centralOrdinaryPlanePermutationCartan (ε : Fin s → Bool) : h ≃ₗ⁅ℂ⁆ h :=
  (centralOrdinaryPlanePermutationAdjoint hs ε).ofSubalgebras h h
    (planePermutationAdjoint_maps_cartan hs ε)

theorem centralOrdinaryPlanePermutationCartan_val (ε : Fin s → Bool) (H : h) :
    (centralOrdinaryPlanePermutationCartan hs ε H).val =
      centralOrdinaryPlanePermutationAdjoint hs ε H.val := rfl

theorem centralOrdinaryPlanePermutationCartan_coordinates (ε : Fin s → Bool) (H : h) :
    centralCommonCartanCoordinates s hs (centralOrdinaryPlanePermutationCartan hs ε H) =
      centralCommonCartanCoordinates s hs H ∘ σ ε := by
  funext i
  rw [centralCommonCartanCoordinates_apply, centralOrdinaryPlanePermutationCartan_val,
    planePermutation_cartan_matrix hs ε H, Matrix.diagonal_apply_eq]
  rfl

theorem centralOrdinaryPlanePermutationCartan_involutive (ε : Fin s → Bool) :
    Function.Involutive (centralOrdinaryPlanePermutationCartan hs ε) := by
  intro H
  apply (centralCommonCartanCoordinates s hs).injective
  rw [centralOrdinaryPlanePermutationCartan_coordinates,
    centralOrdinaryPlanePermutationCartan_coordinates]
  funext i
  exact congrArg (centralCommonCartanCoordinates s hs H) (permutePlaneAxis_involutive hs ε i)

theorem centralOrdinaryPlanePermutationAdjoint_rootEquiv (ε : Fin s → Bool) :
    ∃ F : (h).root ≃ (h).root,
      (∀ (α : (h).root) (H : h), (F α).1 (centralOrdinaryPlanePermutationCartan hs ε H) = α.1 H) ∧
      (∀ (α : (h).root) (X : g),
        centralOrdinaryPlanePermutationAdjoint hs ε X ∈ rootSpace h ((F α).1 : h → ℂ) ↔
          X ∈ rootSpace h (α.1 : h → ℂ)) := by
  letI : IsKilling ℂ g := isKilling_complexification
  exact exists_rootEquiv_with_weights h h _ (planePermutationAdjoint_maps_cartan hs ε)

/-- On each paired plane the actual reflection negates its coordinate
difference exactly when the orientation is negative. -/
theorem centralOrdinaryPlanePermutationCartan_difference (ε : Fin s → Bool)
    (H : h) (q : Fin s) :
    let a := centralOrdinaryPlaneAxis hs q
    let z := centralCommonCartanCoordinates s hs
    let H' := centralOrdinaryPlanePermutationCartan hs ε H
    z H' a - z H' a.rev =
      if ε q then z H a - z H a.rev else z H a.rev - z H a := by
  intro a z H'
  let j : Fin (n - s) := Fin.castLE (by omega) q
  have ha : centralSplitAxis s hs a = j :=
    (centralSplitAxis_eq_iff s hs j a).mpr (Or.inl rfl)
  have hr : centralSplitAxis s hs a.rev = j :=
    (centralSplitAxis_eq_iff s hs j a.rev).mpr (Or.inr ⟨q.isLt, rfl⟩)
  have hpair : centralPairedAxes s hs a = a.rev := by
    rw [centralPairedAxes_apply]
    exact if_pos (Or.inl (show a.val < s from q.isLt))
  have hpair' : centralPairedAxes s hs a.rev = a := by
    rw [← hpair]
    exact (centralPairedAxes s hs).left_inv a
  rw [centralOrdinaryPlanePermutationCartan_coordinates]
  change z H (permutePlaneAxis hs ε a) - z H (permutePlaneAxis hs ε a.rev) = _
  have hj : j.val < s := q.isLt
  have he : ε ⟨j.val, hj⟩ = ε q := rfl
  simp only [permutePlaneAxis, ha, hr, planeSelected, dif_pos hj, he, hpair, hpair']
  cases ε q <;> rfl

/-- The compact plane reflections fix the entire ambient enveloping centre. -/
theorem centralOrdinaryPlanePermutationAdjoint_center (ε : Fin s → Bool)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    envelopingCenterMapOfLieEquiv (centralOrdinaryPlanePermutationAdjoint hs ε) z = z := by
  let p := centralOrdinaryPlanePermutationPoint hs ε
  let e := centralOrdinaryPlanePermutationAdjoint hs ε
  let U := UniversalEnvelopingAlgebra ℂ g
  let d := EnvelopingCoaction.comodule (G).adjoint (G).preservesBracket
  let u := TauCeti.UniversalEnvelopingAlgebra.map ℂ e.toLieHom
  let Ev := (Algebra.TensorProduct.rid ℂ ℂ U).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ U) p)
  have hEv : Ev.toLinearMap = LinearMap.tensorComponent p.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change (Algebra.TensorProduct.rid ℂ ℂ U) (a ⊗ₜ[ℂ] p b) = _
    rw [Algebra.TensorProduct.rid_tmul, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply]
  have hu : u = Ev.comp (EnvelopingCoaction.algebraMap (G).adjoint (G).preservesBracket) := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro X
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    letI := (G).adjoint
    letI := d
    have he := atPoint_natural p
      (EnvelopingCoaction.generatorHom (G).adjoint (G).preservesBracket).toLinearMap
      (EnvelopingCoaction.generatorHom (G).adjoint (G).preservesBracket).map_coact X
    change LinearMap.tensorComponent p.toLinearMap
        (EnvelopingCoaction.algebraMap (G).adjoint (G).preservesBracket
          (UniversalEnvelopingAlgebra.ι ℂ X)) =
      UniversalEnvelopingAlgebra.ι ℂ (atPoint p (G).adjoint X) at he
    change UniversalEnvelopingAlgebra.ι ℂ (e X) =
      Ev (EnvelopingCoaction.algebraMap (G).adjoint (G).preservesBracket
        (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [← LinearMap.congr_fun hEv
      (EnvelopingCoaction.algebraMap (G).adjoint (G).preservesBracket
        (UniversalEnvelopingAlgebra.ι ℂ X))] at he
    simpa only [e, centralOrdinaryPlanePermutationAdjoint, atPointLieEquiv_apply,
      AlgHom.toLinearMap_apply] using he.symm
  apply Subtype.ext
  change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toAlgHom z.val = z.val
  rw [show (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toAlgHom = u from
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom ℂ e, hu]
  change Ev (d.coact z.val) = z.val
  rw [originalSymplectic_envelopingCenter_fixed n z]
  change (Algebra.TensorProduct.rid ℂ ℂ U) (z.val ⊗ₜ[ℂ] p 1) = z.val
  rw [map_one, Algebra.TensorProduct.rid_tmul, one_smul]

end ClassicalFPP.SectionFour
