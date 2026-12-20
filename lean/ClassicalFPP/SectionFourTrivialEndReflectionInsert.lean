import ClassicalFPP.SectionFourTrivialEndReflectionFrame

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

/-- On insertion of a point of the active compact subgroup, the
framed wall action has identity in every other factor. -/
theorem prescribedEndActivePoint_insert
    {r : ℕ} (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1)) (q : Fin b) (y : Fin (r + 1) → ℝ) :
    let L := ComplementaryRootSignature.endBlockMap (.inr (.inr q) : J)
    let l := L ∘ lemma47ProductBlockLabel (n := r) e
    let g := lemma47CompactIsotropicFrame e
    let C := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
    let A' := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)
    let E := prescribedEndActiveEquiv e q
    let a := blockAxesOfEquiv l none E.symm
    ∀ (f : WithConv (C →ₐ[ℂ] ℂ) →* matrixBlockPoints l)
      (_ : ∀ p, matrixBlockPointsEmbedding l (f p) = g⁻¹ * lemma47SignedWallNativePoint y p * g)
      (Q : C →ₐc[ℂ] A') (_ : Q.comp (lemma47SplitCompactComplexRestriction y) =
        lemma47NativeBlockCoordinate a)
      (p : WithConv (A' →ₐ[ℂ] ℂ)),
      f (toConv (p.ofConv.comp Q.toAlgHom)) = Pi.mulSingle none
        (Units.map (Matrix.reindexAlgEquiv ℂ ℂ E).toMonoidHom
          ((originalNativeSymplecticMatrixCoordinates (m + 1)).points p)) := by
  intro L l g C A' E a f hf Q hQ p
  let u := (originalNativeSymplecticMatrixCoordinates (m + 1)).points p
  let v := Units.map (Matrix.reindexAlgEquiv ℂ ℂ E).toMonoidHom u
  have hpoint : (toConv (p.ofConv.comp Q.toAlgHom) : WithConv (C →ₐ[ℂ] ℂ)).ofConv.comp
      (lemma47SplitCompactComplexRestriction y).toAlgHom =
        p.ofConv.comp (lemma47NativeBlockCoordinate a).toAlgHom := by
    change (p.ofConv.comp Q.toAlgHom).comp (lemma47SplitCompactComplexRestriction y).toAlgHom = _
    rw [AlgHom.comp_assoc,← BialgHom.comp_toAlgHom,hQ]
  let Rg := Matrix.reindexAlgEquiv ℂ ℂ a
  let W := Matrix.fromBlocks u.val 0 0 (1 : Matrix {i : Fin (r + 1) // l i ≠ none}
    {i : Fin (r + 1) // l i ≠ none} ℂ)
  have hN : (lemma47SignedWallNativePoint y (toConv (p.ofConv.comp Q.toAlgHom))).val =
      Rg W := by
    change ((originalNativeSymplecticMatrixCoordinates (r + 1)).points (toConv _)).val = _
    rw [hpoint]
    apply Rg.symm.injective
    rw [Rg.symm_apply_apply]
    exact lemma47NativeBlockCoordinate_atPoint a p
  have hv : v.val.submatrix E E = u.val :=
    (Matrix.reindexAlgEquiv ℂ ℂ E).symm_apply_apply u.val
  have hBlock : (matrixBlockPointsEmbedding l (Pi.mulSingle none v)).val.submatrix a a = W :=
    (matrixBlockPointsEmbedding_single l none E.symm v).trans
      (congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦ Matrix.fromBlocks X 0 0 1) hv)
  apply matrixBlockPointsEmbedding_injective l
  rw [hf]
  apply Units.ext
  change (g⁻¹).val * (lemma47SignedWallNativePoint y (toConv (p.ofConv.comp Q.toAlgHom))).val * g.val =
    (matrixBlockPointsEmbedding l (Pi.mulSingle none v)).val
  calc
    _ = (g⁻¹).val * Rg W * g.val := congrArg (fun X ↦ (g⁻¹).val * X * g.val) hN
    _ = Rg W := prescribedEndFrame_conj_insert e q a (fun _ ↦ rfl) u.val
    _ = _ := Rg.symm.injective ((Rg.symm_apply_apply W).trans hBlock.symm)

end ClassicalFPP.SectionFour
