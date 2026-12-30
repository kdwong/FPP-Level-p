import ClassicalFPP.SectionEightFineCentralizer
import ClassicalFPP.SectionEightUnitaryCut

/-! The fine Levi acts faithfully by matrices preserving the absolute contents. -/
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

include hg in
theorem fine_diagonal :
    (C.phi Q.grading.val).val = diagonal (D₀) := by
  rw [← V.grading_eq,V.include_eq,hg,C.diag,diagonalElement,C.coords.apply_symm_apply]
  rfl

include hg in
theorem fine_commute (X : Q.l) :
    ⁅(C.phi X.val).val,diagonal (D₀)⁆ = 0 :=
  (centralizer_coordinates C.phi Q.grading.val (D₀) (C.fine_diagonal V S hg) _).mp
    ((OrthogonalCut.mem_levi Q _).mp X.property)

include hg in
theorem fine_stable (X : Q.l) :
    ⁅(C.phi X.val).val,diagonal (S₀)⁆ = 0 :=
  S.fine_stable _ (C.fine_commute V S hg X)

def fineMatrix : Q.l →ₗ⁅ℂ⁆ (M₀) where
  toFun X := (C.phi X.val).val.submatrix (j₀) (j₀)
  map_add' X Y := by
    change (C.phi (X.val + Y.val)).val.submatrix (j₀) (j₀) = _
    rw [map_add]
    rfl
  map_smul' z X := by
    change (C.phi (z • X.val)).val.submatrix (j₀) (j₀) = _
    rw [map_smul]
    rfl
  map_lie' {X Y} := by
    change (C.phi ⁅X.val,Y.val⁆).val.submatrix (j₀) (j₀) =
      ⁅(C.phi X.val).val.submatrix (j₀) (j₀),(C.phi Y.val).val.submatrix (j₀) (j₀)⁆
    rw [C.phi.map_lie]
    change (⁅(C.phi X.val).val,(C.phi Y.val).val⁆).submatrix (j₀) (j₀) = _
    have sub (A B : Matrix (J) (J) ℂ) : (A-B).submatrix (j₀) (j₀) =
        A.submatrix (j₀) (j₀) - B.submatrix (j₀) (j₀) := rfl
    rw [Ring.lie_def,Ring.lie_def,sub,S.fineLevel.submatrix_mul (C.fine_stable V S hg X),
      S.fineLevel.submatrix_mul (C.fine_stable V S hg Y)]

theorem fineMatrix_injective : Function.Injective (C.fineMatrix V S hg) := by
  intro X Y he
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply C.phi.injective
  change C.phi (X-Y).val = C.phi 0
  rw [map_zero]
  apply S.fineLevel.vanishing (C.phi (X-Y).val) (fun _ _ _ ↦ ⟨Set.mem_univ _,Set.mem_univ _⟩)
    (C.fine_stable V S hg (X-Y))
  change C.fineMatrix V S hg (X-Y) = 0
  rw [map_sub,he,sub_self]

theorem fineMatrix_entry (X : Q.l) (i k : Fin n) (h : S.content i ≠ S.content k) :
    C.fineMatrix V S hg X i k = 0 := by
  by_contra hn
  have he := (commute_diagonal_iff _ _).mp (C.fine_commute V S hg X) ((j₀) i) ((j₀) k) hn
  rw [S.fineAxis_eigen,S.fineAxis_eigen] at he
  exact h (Complex.ofReal_injective he)

end StarCoordinates

end ClassicalFPP.SectionEight
