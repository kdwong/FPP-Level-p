import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTensor
import ClassicalFPP.RetainedSymplecticDiagonalCentralizer

/-! The complex symplectic product action and its diagonal torus on the actual coefficient. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

variable (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
local notation "p" => quaternionicOrdinaryCompactProductEval s m d g

/-- Every complex symplectic product point acts on an actual symmetric
line by the literal symmetric power of its prescribed rank-one matrix. -/
theorem quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct
    (i : Fin s) (k : ℕ) (v : (quaternionicResidualOrdinarySymmetricLine s m i k).V) :
    quaternionicResidualOrdinarySymmetricLineCoordinates s m i k
      (atPoint p (quaternionicResidualOrdinarySymmetricLine s m i k).coaction v) =
      symmetricPowerLinearMap (symplecticLinePairAction (g.1 i).val) k
        (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k v) := by
  let U := quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
  let E := quaternionicResidualRegularFibreCoordinates s m i
  have he : E.conj (atPoint p U.coaction) = symplecticLinePairAction (g.1 i).val := by
    apply LinearMap.ext
    intro z
    change E (atPoint p U.coaction (E.symm z)) = _
    have h := quaternionicResidualRegularFibreCoordinates_atProductPoint s m g i (E.symm z)
    exact h.trans (congrArg (symplecticLinePairAction (g.1 i).val) (E.apply_symm_apply z))
  exact (quaternionicResidualOrdinarySymmetricLineCoordinates_atPoint s m i k p v).trans
    (congrArg (fun f ↦ symmetricPowerLinearMap f k
      (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k v)) he)

/-- The prescribed full tensor coordinates intertwine every complex
symplectic product point, with trivial action of the residual factor. -/
theorem quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
    (lam : Fin s → ℕ) (v : (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V) :
    quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
      (atPoint p (quaternionicResidualOrdinarySymmetricCoefficient s m lam).coaction v) =
      PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap (symplecticLinePairAction (g.1 i).val) (lam i))
        (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam v) :=
  LinearMap.congr_fun (pairTensorFoldCoordinates_atPoint
    (fun i ↦ quaternionicResidualOrdinarySymmetricLine s m i (lam i))
    (fun i ↦ Sym[ℂ]^(lam i) (ℂ × ℂ))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m i (lam i)) p
    (fun i ↦ symmetricPowerLinearMap (symplecticLinePairAction (g.1 i).val) (lam i))
    (fun i ↦ quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct s m g i (lam i))) v

/-- A point of the actual inducing compact centralizer obtained from
the diagonal symplectic tori of the line and residual factors. -/
def quaternionicResidualOrdinaryDiagonalPoint (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) : B →ₐ[ℂ] ℂ :=
  quaternionicOrdinaryCompactProductEval s m d
    (fun i ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i), symplecticDiagonalMatrix_mem _⟩,
      ⟨symplecticDiagonalMatrix w, symplecticDiagonalMatrix_mem _⟩)


private theorem diagonal_tensor (lam : Fin s → ℕ) (z : Fin s → ℂˣ) :
    PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap
      (symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i))) (lam i))
        (quaternionicResidualCoefficientHighest lam) =
      (∏ i, (z i : ℂ) ^ lam i) • quaternionicResidualCoefficientHighest lam := by
  simp only [quaternionicResidualCoefficientHighest, PiTensorProduct.map_tprod]
  have hl (i : Fin s) :
      symmetricPowerLinearMap
        (symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i))) (lam i)
        (quaternionicLineComplexHighest (lam i)) =
      (z i : ℂ) ^ lam i • quaternionicLineComplexHighest (lam i) := by
    have hd : symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i)) (1, 0) =
        (z i : ℂ) • ((1, 0) : ℂ × ℂ) := by
      simp [symplecticLinePairAction, symplecticDiagonalMatrix, Matrix.diagonal_apply]
    have hs := symmetricPowerLinearMap_tprod
      (symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i)))
      (lam i) (fun _ ↦ ((1, 0) : ℂ × ℂ))
    have ht := congrArg (SymmetricPower.tprod ℂ) (funext (fun _ : Fin (lam i) ↦ hd))
    have hm : SymmetricPower.tprod ℂ (fun _ : Fin (lam i) ↦ (z i : ℂ) • ((1, 0) : ℂ × ℂ)) =
        (z i : ℂ) ^ lam i • quaternionicLineComplexHighest (lam i) := by
      simpa only [Finset.prod_const, Finset.card_fin, quaternionicLineComplexHighest] using
        (SymmetricPower.tprod ℂ (ι := Fin (lam i)) (M := ℂ × ℂ)).map_smul_univ
          (fun _ ↦ (z i : ℂ)) (fun _ ↦ ((1, 0) : ℂ × ℂ))
    exact hs.trans (ht.trans hm)
  simp only [hl]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ (fun i ↦ (z i : ℂ) ^ lam i)
    (fun i ↦ quaternionicLineComplexHighest (lam i))

private theorem eigen_preimage {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (C : V ≃ₗ[ℂ] W)
    (f : V → V) (a : W → W) (v : W) (c : ℂ)
    (he : ∀ x, C (f x) = a (C x)) (hv : a v = c • v) :
    f (C.symm v) = c • C.symm v := by
  apply C.injective
  rw [he,map_smul,C.apply_symm_apply,hv]

/-- The original highest tensor has its prescribed diagonal character
at every point of the complex torus in the actual inducing group. -/
theorem quaternionicResidualOrdinaryHighest_diagonal
    (lam : Fin s → ℕ) (z : Fin s → ℂˣ) (w : Fin m → ℂˣ) :
    let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
    let h := C.symm (quaternionicResidualCoefficientHighest lam)
    atPoint (quaternionicResidualOrdinaryDiagonalPoint s m z w)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam).coaction h =
      (∏ i, (z i : ℂ) ^ lam i) • h := by
  intro C h
  exact eigen_preimage C
    (atPoint (quaternionicResidualOrdinaryDiagonalPoint s m z w)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam).coaction)
    _ (quaternionicResidualCoefficientHighest lam) _
    (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct s m
      (fun i ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ z i), symplecticDiagonalMatrix_mem _⟩,
        ⟨symplecticDiagonalMatrix w, symplecticDiagonalMatrix_mem _⟩) lam)
    (diagonal_tensor s lam z)

end ClassicalFPP.SectionFive
