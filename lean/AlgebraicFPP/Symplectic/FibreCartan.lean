import AlgebraicFPP.Symplectic.FibreRealization
import ClassicalFPP.SectionFourParabolicMatrixParameterSeparation

/-! Restriction of Cartan weights to one whole matrix factor. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction.Fibre.Realization
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {x : ℝ}
  {n : ℕ} (D : Realization Q.l w) (e : Fin n ≃ {i // w i = x})
  (hd : ∀ H : Q.C.h, (D.matrix (LieSubalgebra.inclusion Q.cartan_le_levi H)).IsDiag)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => (D.project e).comp (j)
local notation "S" => (D.project e).ker

def diagonal (hd : ∀ H : Q.C.h, (D.matrix (LieSubalgebra.inclusion Q.cartan_le_levi H)).IsDiag) :
    Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n where
  toFun H := ⟨(f) H,by
    change (restrict e (D.matrix ((j) H))).IsDiag
    intro i k hik
    exact hd H (show (e i).val ≠ (e k).val from fun h ↦ hik (e.injective (Subtype.ext h)))⟩
  map_add' H K := Subtype.ext (map_add (f) H K)
  map_smul' c H := Subtype.ext (map_smul (f) c H)
  map_lie' {H K} := Subtype.ext ((f).map_lie H K)

theorem diagonal_square :
    (matrixDiagonalLie n).incl.comp (D.diagonal (Q := Q) e hd) =
      ((LieHom.fst ℂ (M) (S)).comp (D.product e).symm.toLieHom).comp
        (LieSubalgebra.inclusion Q.cartan_le_levi) := by
  apply LieHom.ext
  intro H
  rfl

local notation "r" => D.diagonal (Q := Q) e hd
local notation "hr" => D.diagonal_square (Q := Q) e hd

theorem section_matrix (i : Fin n) :
    D.matrix ((j) (productMatrixCartanInclusion Q n (D.product e) (r) (hr)
      (matrixDiagonalUnit n i))) = single (e i).val (e i).val 1 := by
  change D.matrix (D.product e ((matrixDiagonalUnit n i).val,0)) = _
  rw [matrixDiagonalUnit_coe,D.product_single]

theorem parameter (b : Basis I ℂ Q.C.h)
    (hb : ∀ i, D.matrix ((j) (b i)) = single i i 1) (lam : Dual ℂ Q.C.h) (i : Fin n) :
    productMatrixParameterRow Q n (D.product e) (r) (hr) lam i =
      b.dualBasis.repr lam (e i).val := by
  rw [productMatrixParameterRow,Basis.dualBasis_repr]
  apply congrArg lam
  have h := D.inj ((D.section_matrix (Q := Q) e hd i).trans (hb (e i).val).symm)
  have h' := congrArg (fun Y : Q.l ↦ Y.val) h
  exact Subtype.ext h'

end ClassicalFPP.PolarRestriction.Fibre.Realization
