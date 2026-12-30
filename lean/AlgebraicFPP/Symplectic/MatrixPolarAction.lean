import AlgebraicFPP.Symplectic.DerivedPolarAction
import AlgebraicFPP.Symplectic.PolarScalars
import ClassicalFPP.SectionFourParabolicMatrixParameterSeparation

/-! The action of the block involution on the full Levi Cartan. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] (n : ℕ) [Nonempty (Fin n)]
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "a" => axis e
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "H" => productMatrixCartanInclusion Q n e r hr
local notation "Z" => productMatrixScalarCenter Q n e r hr
local notation "z" => Q.leviCenterCartanInclusion (Z)
local notation "E" => matrixDiagonalUnit n

namespace Frame
variable {s : Fin n → Bool} (D : Frame s) (b : Bool)
local notation "k" => D.onFactor e b
local notation "π" => D.permutation b

include hr in
private theorem diagonal_image (L : matrixDiagonalLie n) :
    (a) (D.blockEquiv b L.val) ∈ Q.leviCartan := by
  have h₁ : (a) 1 ∈ Q.leviCartan := (z).property
  have h₂ (i) : (a) (single i i 1) ∈ Q.leviCartan := by
    rw [← matrixDiagonalUnit_coe]
    exact ((H) ((E) i)).property
  have he : L.val = ∑ i, L.val i i • single i i 1 := by
    have h := congrArg (matrixDiagonalLie n).incl (matrixDiagonalUnit_span n L)
    have inc (A : matrixDiagonalLie n) : (matrixDiagonalLie n).incl A = A.val := rfl
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [map_smul,inc,matrixDiagonalUnit_coe]
  rw [he,map_sum,map_sum]
  apply Submodule.sum_mem Q.leviCartan.toSubmodule
  intro i _
  rw [map_smul,map_smul,D.block_diagonal,map_sub,map_smul]
  exact Q.leviCartan.smul_mem _ (Q.leviCartan.sub_mem (Q.leviCartan.smul_mem _ h₁) (h₂ _))

include hr in
theorem preserves_cartan : ∀ x ∈ Q.leviCartan, (k) x ∈ Q.leviCartan := by
  intro x hx
  let t : Q.C.h := ⟨x.val,hx⟩
  have he : (e.symm x).1 = (r t).val := (DFunLike.congr_fun hr t).symm
  have hu : (k) x - x ∈ Q.leviCartan := by
    rw [D.factor_sub,he,map_sub]
    exact Q.leviCartan.sub_mem (D.diagonal_image Q n e r hr b _) ((H) (r t)).property
  simpa only [sub_add_cancel] using Q.leviCartan.add_mem hu hx

local notation "K" => cartanAction Q (k) (D.preserves_cartan Q n e r hr b)

/-- A matrix diagonal unit is sent to the negative of the matched
unit plus a scalar matrix. -/
theorem cartan_unit (i : Fin n) :
    (K) ((H) ((E) i)) = (2 / (n : ℂ)) • (z) - (H) ((E) ((π) i)) := by
  apply Subtype.ext
  change ((k) ((a) ((E) i).val)).val =
    ((2 / (n : ℂ)) • ((a) 1) - (a) ((E) ((π) i)).val).val
  rw [D.axis_apply,matrixDiagonalUnit_coe,D.block_diagonal,map_sub,map_smul,
    Fintype.card_fin,matrixDiagonalUnit_coe]

theorem cartan_scalar : (K) (z) = (z) := by
  apply Subtype.ext
  change ((k) ((a) 1)).val = ((a) 1).val
  rw [D.axis_apply,D.block_one]

end Frame
end ClassicalFPP.PolarRestriction
