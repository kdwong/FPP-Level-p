import ClassicalFPP.SectionFiveQuaternionicOrdinaryUntwistedTensorHom
import ClassicalFPP.SectionFiveQuaternionicFullTensorCharacterWeights

/-! The actual highest coefficient lifted after the fixed negative quarter-turn. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
  quaternionicLieCentralizerHopfIdeal quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullDiagonalCoordinate
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "C₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Coord" => ℂ ⊗[ℝ] C₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "φ" => quaternionicResidualOrdinaryFullDiagonalCoordinate s m
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
private local instance coefficientTensorGroup (lam : Weight s) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

private def diagonalProduct (t : Fin (s + m) → ℂˣ) :
    (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ :=
  (fun i ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ t (i.castAdd m)),
      symplecticDiagonalMatrix_mem _⟩,
    ⟨symplecticDiagonalMatrix (fun j ↦ t (j.natAdd s)), symplecticDiagonalMatrix_mem _⟩)

private theorem diagonalProduct_negative (t : Fin (s + m) → ℂˣ) :
    (quaternionicOrdinaryCompactProductHom s m ℂ (diagonalProduct s m t)).2 =
      symplecticLineProduct (Fin s) ℂ (diagonalProduct s m t).1 := by
  apply Subtype.ext
  rw [quaternionicOrdinaryCompactProductHom_right, symplecticSignConjugation_blocks]
  ext (i | i) (j | j) <;>
    simp [diagonalProduct, symplecticLineProduct, symplecticLineProductMatrix,
      Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, symplecticLineIndices,
      Matrix.blockDiagonal_apply, symplecticDiagonalMatrix, Matrix.diagonal_apply,
      Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply]

variable (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
  (η : CompactType (quaternionicCompactCoordinateAlgebra s))
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
  (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s)

/-- Every original nonzero Frobenius map has a preimage of the actual
highest coefficient in the full inducing character, after the prescribed
fixed change of coordinates. The vector and its character are constructed
by the established character-lifting theorem of Section 4. -/
theorem quaternionicUntwistedTensorMap_lift_highest_character :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ), w ≠ 0 ∧
        quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f w =
          quaternionicResidualCoefficientHighest lam ∧
        ∀ t : Fin (s + m) → ℂˣ,
          atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
            (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom)
            (productRationalTensor τ.action η.action) w =
              (∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i) • w := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f hf
  let c := productRationalTensor τ.action η.action
  let ct := corestrictRationalComodule (φ).toCoalgHom c
  let F := quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f
  let E := fun t : Fin (s + m) → ℂˣ ↦
    PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap
      (symplecticLinePairAction ((diagonalProduct s m t).1 i).val) (lam i))
  let χ := fun t : Fin (s + m) → ℂˣ ↦ ∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i
  have ht (t : Fin (s + m) → ℂˣ) (w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :
      atPoint (SectionFour.diagonalLaurentEvaluation (s + m) t) ct w =
        atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
          (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom) c w :=
    (SectionFour.pairCoordinate_corestrict_atPoint (φ) c
      (SectionFour.diagonalLaurentEvaluation (s + m) t) w).trans
        (congrArg (fun p ↦ atPoint p c w)
          (quaternionicResidualOrdinaryFullDiagonalCoordinate_point s m t))
  have hF (t : Fin (s + m) → ℂˣ) (w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :
      F (atPoint (SectionFour.diagonalLaurentEvaluation (s + m) t) ct w) = E t (F w) := by
    let g := diagonalProduct s m t
    have hp := quaternionicOrdinaryCompactProductEval_comp_restriction s m g
    have hs := quaternionicTensor_at_symplectic_point (s + m) s τ.action η.action
      (quaternionicOrdinaryCompactProductHom s m ℂ g).1
      (quaternionicOrdinaryCompactProductHom s m ℂ g).2 w
    have hpoint : atPoint (SectionFour.diagonalLaurentEvaluation (s + m) t) ct w =
        TensorProduct.map
          (quaternionicCompactSymplecticRepresentation (s + m) τ.action
            (quaternionicOrdinaryCompactProductHom s m ℂ g).1)
          (quaternionicCompactSymplecticRepresentation s η.action
            (symplecticLineProduct (Fin s) ℂ g.1)) w := by
      have he := (ht t w).trans ((congrArg (fun p ↦ atPoint p c w) hp).trans hs)
      have hn : (quaternionicOrdinaryCompactProductHom s m ℂ g).2 =
          symplecticLineProduct (Fin s) ℂ g.1 := diagonalProduct_negative s m t
      exact he.trans (congrArg (fun h : Matrix.symplecticGroup (Fin s) ℂ ↦
        TensorProduct.map
          (quaternionicCompactSymplecticRepresentation (s + m) τ.action
            (quaternionicOrdinaryCompactProductHom s m ℂ g).1)
          (quaternionicCompactSymplecticRepresentation s η.action h) w) hn)
    exact (congrArg F hpoint).trans
      (quaternionicResidualOrdinaryUntwistedTensorMap_product s m τ η δ hprod lam f g w)
  have hy (t : Fin (s + m) → ℂˣ) :
      E t (quaternionicResidualCoefficientHighest lam) =
        χ t • quaternionicResidualCoefficientHighest lam := by
    let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
    let y := C.symm (quaternionicResidualCoefficientHighest lam)
    have h₁ := quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
      s m (diagonalProduct s m t) lam y
    have h₂ := quaternionicResidualOrdinaryHighest_diagonal s m lam
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))
    simpa only [C, y, LinearEquiv.apply_symm_apply, map_smul] using
      h₁.symm.trans (congrArg C h₂)
  have hs := quaternionicResidualOrdinaryUntwistedTensorMap_surjective s m τ η δ hprod lam f hf
  obtain ⟨w, hw, hwχ⟩ := diagonalLaurent_lift_character (s + m) ct E F hF χ
    (quaternionicResidualCoefficientHighest lam) hy (hs _)
  refine ⟨w, ?_, hw, fun t ↦ (ht t w).symm.trans (hwχ t)⟩
  intro hz
  exact quaternionicResidualCoefficientHighest_ne_zero lam
    (hw.symm.trans ((congrArg F hz).trans F.map_zero))

/-- The lifted original tensor has every prescribed ordinary Cartan
weight, and every residual positive Cartan operator annihilates it. -/
theorem quaternionicUntwistedTensorMap_lift_full_weights :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ), w ≠ 0 ∧
        quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f w =
          quaternionicResidualCoefficientHighest lam ∧
        (∀ i : Fin s,
          TensorProduct.map (quaternionicCompactMatrixAction (s + m) τ.action
            (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
          TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s η.action
            (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w) ∧
        (∀ j : Fin m,
          TensorProduct.map (quaternionicCompactMatrixAction (s + m) τ.action
            (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w = 0) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f hf
  obtain ⟨w, hw, hFw, hchar⟩ :=
    quaternionicUntwistedTensorMap_lift_highest_character s m τ η δ hprod lam f hf
  exact ⟨w, hw, hFw,
    quaternionicFullSharedTensor_weights_of_inducing_character s m τ.action η.action lam w hchar⟩

end ClassicalFPP.SectionFive
