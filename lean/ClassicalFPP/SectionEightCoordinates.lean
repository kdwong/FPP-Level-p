import ClassicalFPP.PairedDiagonal
import ClassicalFPP.PairedMatrixRoots
import ClassicalFPP.MatrixCorootTrace
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.RationalFirstLevel

/-! The isotropic coordinates for the pair (so(2n),gl(n)). -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n

/-- Isotropic coordinates, the Cartan involution, and the ordered compact
diagonal. The two choices of connected linear covering group have the same
complexified coordinates. -/
structure StarCoordinates (D : CompactWeightData P) (n : ℕ) where
  phi : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opposite (n := n)))
  theta (X : ℂ ⊗[ℝ] g₀) :
    (phi (complexificationLieEquiv P.theta X)).val = matrixTheta side (phi X).val
  coords : D.h ≃ₗ[ℂ] (Fin n → ℂ)
  diag (T : D.h) : (phi ((T : P.k) : ℂ ⊗[ℝ] g₀)).val = diagonal (diagonalEntries (coords T))
  order : StrictAnti fun i ↦ (coords D.positiveElement i).re

namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))

def basis : Module.Basis (Fin n) ℂ (Module.Dual ℂ D.h) :=
  (Module.Basis.ofEquivFun C.coords).dualBasis

theorem basis_apply (i : Fin n) (T : D.h) : C.basis i T = C.coords T i := by
  simp [basis,Module.Basis.ofEquivFun_repr_apply]

def weights : J → Module.Dual ℂ D.h := Sum.elim C.basis (-⇑C.basis)

theorem weights_apply (i : J) (T : D.h) :
    C.weights i T = diagonalEntries (C.coords T) i := by
  cases i <;> simp [weights,diagonalEntries,basis_apply]

def compact : P.k →ₗ⁅ℂ⁆ L := C.phi.toLieHom.comp P.k.incl

theorem compact_injective : Function.Injective C.compact :=
  fun _ _ h ↦ Subtype.ext (C.phi.injective h)

theorem compact_diagonal (T : D.h) :
    (C.compact T.val).val = diagonal (fun i ↦ C.weights i T) := by
  simp_rw [weights_apply]
  exact C.diag T

theorem compact_fixed (X : P.k) : matrixTheta (color) (C.compact X).val = (C.compact X).val := by
  have he := C.theta X.val
  rw [(cartan_compact_iff_complexTheta_fixed P _).mp X.property] at he
  exact he.symm

theorem compact_root (α : D.h.root) :
    ∃ i j, i ≠ j ∧ α.1.toLinear = C.basis i - C.basis j := by
  obtain ⟨i,j,hc,_,hn,he⟩ := compactRoot_matrix_entries D.h (opp) opposite_twice (color)
    C.compact C.compact_injective C.weights C.compact_diagonal C.compact_fixed α
  have hij : i ≠ j := by rintro rfl; exact hn (sub_self _)
  rcases i with i | i <;> rcases j with j | j
  · exact ⟨i,j,fun h ↦ hij (congrArg Sum.inl h),he⟩
  · cases hc
  · cases hc
  refine ⟨j,i,fun h ↦ hij (congrArg Sum.inr h.symm),?_⟩
  change α.1.toLinear = -C.basis i - -C.basis j at he
  rw [he]
  abel

theorem positive_root (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    ∃ i j, i < j ∧ α.1.toLinear = C.basis i - C.basis j := by
  obtain ⟨i,j,_,h⟩ := C.compact_root α
  refine ⟨i,j,C.order.lt_iff_gt.mp ?_,h⟩
  change 0 < ((α.1 : Module.Dual ℂ D.h) D.positiveElement).re at ha
  rwa [h,LinearMap.sub_apply,basis_apply,basis_apply,Complex.sub_re,sub_pos] at ha

end StarCoordinates
end ClassicalFPP.SectionEight
