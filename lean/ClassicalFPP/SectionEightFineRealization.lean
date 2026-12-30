import ClassicalFPP.SectionEightFineLevi
import AlgebraicFPP.Symplectic.FibreRealization

/-! The individual content spaces give the complete matrix decomposition, including the torus at zero. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.signedContent)
local notation "j₀" => Sites.fineAxis S
local notation "D₀" => Sites.fineEigen S
local notation "S₀" => Sites.fineSign S
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₀" => LieSubalgebra.inclusion Q.cartan_le_levi
namespace StarCoordinates

open PolarRestriction

theorem fine_single (i k : Fin n) (h : S.content i = S.content k) :
    ∃ X : Q.l, C.fineMatrix V S hg X = Matrix.single i k 1 ∧
      C.phi X.val = R ((j₀) i) ((j₀) k) := by
  let Z := R ((j₀) i) ((j₀) k)
  have hm : C.phi.symm Z ∈ Q.l := by
    rw [OrthogonalCut.mem_levi,centralizer_coordinates C.phi Q.grading.val (D₀)
      (C.fine_diagonal V S hg),C.phi.apply_symm_apply]
    exact S.fine_unit i k h
  refine ⟨⟨_,hm⟩,?_,C.phi.apply_symm_apply Z⟩
  change (C.phi (C.phi.symm Z)).val.submatrix (j₀) (j₀) = _
  rw [C.phi.apply_symm_apply]
  exact S.fineLevel.restrict_unit i k

theorem fine_onto (B : M₀) (h : Fibre.Supported S.content B) :
    ∃ X : Q.l, C.fineMatrix V S hg X = B := by
  have hx (i k : Fin n) : ∃ Y : Q.l,
      C.fineMatrix V S hg Y = Matrix.single i k (B i k) := by
    by_cases he : S.content i = S.content k
    · obtain ⟨X,hX,_⟩ := C.fine_single V S hg i k he
      exact ⟨B i k • X,by rw [map_smul,hX,Matrix.smul_single,smul_eq_mul,mul_one]⟩
    exact ⟨0,by simp [h _ _ he]⟩
  choose Y hY using hx
  refine ⟨∑ i, ∑ k, Y i k,?_⟩
  simp only [map_sum,hY]
  exact (Matrix.matrix_eq_sum_single B).symm

def fineRealization : Fibre.Realization Q.l S.content where
  matrix := C.fineMatrix V S hg
  inj := C.fineMatrix_injective V S hg
  support := C.fineMatrix_entry V S hg
  onto := C.fine_onto V S hg

end StarCoordinates

end ClassicalFPP.SectionEight
