import ClassicalFPP.SectionFourTrivialEndReflectionInsert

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

/-- The active general linear projection supplied by the framed wall
comparison is the actual end matrix in the original end coordinates. -/
theorem prescribedEndActivePoint_native
    {r : ℕ} (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1)) (q : Fin b) (y : Fin (r + 1) → ℝ) :
    let L := ComplementaryRootSignature.endBlockMap (.inr (.inr q) : J)
    let l := L ∘ lemma47ProductBlockLabel (n := r) e
    let g := lemma47CompactIsotropicFrame e
    let C := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
    let E := prescribedEndActiveEquiv e q
    ∀ (f : WithConv (C →ₐ[ℂ] ℂ) →* matrixBlockPoints l)
      (_ : ∀ p, matrixBlockPointsEmbedding l (f p) = g⁻¹ * lemma47SignedWallNativePoint y p * g)
      (p : WithConv (C →ₐ[ℂ] ℂ)),
      (Units.map (Matrix.reindexAlgEquiv ℂ ℂ E.symm).toMonoidHom (f p none)).val =
        (lemma47SignedWallNativePoint y p).val.submatrix (prescribedEndAxes e q) (prescribedEndAxes e q) := by
  intro L l g C E f hf p
  have h := framedWallPoint_blockMatrix l none y g f hf p
  have h' := congrArg (fun X : Matrix {i : Fin (r + 1) // l i = none}
    {i : Fin (r + 1) // l i = none} ℂ ↦ X.submatrix E E) h
  change (Units.map (Matrix.reindexAlgEquiv ℂ ℂ E.symm).toMonoidHom (f p none)).val =
    ((g⁻¹).val * (lemma47SignedWallNativePoint y p).val * g.val).submatrix
      (prescribedEndAxes e q) (prescribedEndAxes e q) at h'
  exact h'.trans (prescribedEndFrame_submatrix_conjugation e q _)

end ClassicalFPP.SectionFour
