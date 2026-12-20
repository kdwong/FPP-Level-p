import ClassicalFPP.SectionFiveQuaternionicProductDefining

/-! Universal symplectic identity for the original compact product action. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 1000000

open Matrix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "I" => Fin p ⊕ Fin q

/-- The original compact product defining matrix preserves the ambient
symplectic form over its entire complex coordinate algebra. -/
theorem quaternionicCompactProductMatrix_symplectic_universal :
    (quaternionicCompactProductMatrix p q).transpose * Matrix.J I B *
      quaternionicCompactProductMatrix p q = Matrix.J I B := by
  ext i j
  apply quaternionicCompactProductAlgebraicPointsSeparate p q
  intro f
  have h := SymplecticGroup.mem_iff'.mp
    (quaternionicCompactProductMatrix_symplectic p q f)
  have hm : (((quaternionicCompactProductMatrix p q).transpose * Matrix.J I B *
      quaternionicCompactProductMatrix p q).map f.toRingHom) =
      ((quaternionicCompactProductMatrix p q).map f).transpose * Matrix.J I ℂ *
        (quaternionicCompactProductMatrix p q).map f := by
    rw [Matrix.map_mul (f := f.toRingHom), Matrix.map_mul (f := f.toRingHom),
      Matrix.transpose_map, Matrix.map_J]
    rfl
  have hj : (Matrix.J I B).map f.toRingHom = Matrix.J I ℂ := Matrix.map_J I f.toRingHom
  change (((quaternionicCompactProductMatrix p q).transpose * Matrix.J I B *
    quaternionicCompactProductMatrix p q).map f.toRingHom) i j =
      ((Matrix.J I B).map f.toRingHom) i j
  rw [hm, hj, h]

def quaternionicCompactProductUniversal : Matrix.symplecticGroup I B :=
  ⟨quaternionicCompactProductMatrix p q,
    (SymplecticGroup.mem_iff').mpr
      (quaternionicCompactProductMatrix_symplectic_universal p q)⟩

end ClassicalFPP.SectionFive
