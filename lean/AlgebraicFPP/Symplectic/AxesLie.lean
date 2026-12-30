import AlgebraicFPP.Symplectic.AxesGrading
import ClassicalFPP.SectionFiveExchangePlaneEmbedding

/-! Direct sum of the two symplectic Lie algebras on a partition of axes. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (s : J ⊕ L ≃ I)
local notation "D[" X "]" => (X ⊕ X)
local notation "M[" X "," R "]" => Matrix (D[X]) (D[X]) R
local notation "U" => D[J] ⊕ D[L]
local notation "sp[" X "]" => LieAlgebra.Symplectic.sp X ℂ

def assemble : (sp[J] × sp[L]) →ₗ⁅ℂ⁆ sp[I] :=
  (symplecticCoordinateLieEquiv s).toLieHom.comp (quaternionicCompactBlockLieHom J L)

theorem assemble_injective : Function.Injective (assemble s) :=
  (symplecticCoordinateLieEquiv s).injective.comp (quaternionicCompactBlockLieHom_injective J L)

theorem assemble_blocks (x : sp[J]) (y : sp[L]) :
    blocks s ℂ (assemble s (x,y)).val = fromBlocks x.val 0 0 y.val := by
  let T := symplecticCoordinateReindex (S := ℂ) s
  let E := quaternionicCompactBlockCoordinates J L
  change E (T.symm (T (E.symm (fromBlocks x.val 0 0 y.val)))) = _
  rw [T.symm_apply_apply,E.apply_symm_apply]

theorem from_blocks {x : sp[I]} {Y : M[J,ℂ]} {Z : M[L,ℂ]}
    (h : blocks s ℂ x.val = fromBlocks Y 0 0 Z) :
    ∃ y : sp[J], ∃ z : sp[L], assemble s (y,z) = x ∧ y.val = Y ∧ z.val = Z := by
  obtain ⟨hy,hz⟩ := (blocks_lie s h).mp x.property
  refine ⟨⟨Y,hy⟩,⟨Z,hz⟩,Subtype.ext ((blocks s ℂ).injective ?_),rfl,rfl⟩
  exact (assemble_blocks s _ _).trans h.symm

end ClassicalFPP.SectionFive.Axes
