import AlgebraicFPP.UnitaryFactorsAction
import AlgebraicFPP.MatrixTwoRowTensor
import AlgebraicFPP.TwoRowCoordinateChange
import AlgebraicFPP.Symplectic.PieriProductHighest
import AlgebraicFPP.UnitaryTwoRowEntries
import AlgebraicFPP.UnitaryRowExtremal
import AlgebraicFPP.Symplectic.PieriRows

/-! Simultaneous tensor inclusion for the two original compact rows. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ContDiff Manifold Matrix.Norms.Operator
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 4700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour UnitarySection
namespace UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "V[" r "]" => Fin r → ℂ
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}
  {C : UnitaryCompactCoordinates A p q} {τ : CompactType A}
local notation "B" => ℂ ⊗[ℝ] A
local notation "K" => AlgebraicGroupLieAlgebra ℂ (B)
open BilinearCoefficient
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)
local notation "I" => Fin (p+q)
variable {δ : CompactType A} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A compact tensor map for a pair of positive row sizes. The
preassigned weight vector is its contraction against an eigenfunctional
of the dual torus. -/
theorem compact_two_row_tensor
    (C : UnitaryCompactCoordinates A p q) (hp : 0 < p) (hq : 0 < q)
    {μ ν : UnitaryWeight p q} (hμ : μ.IsDominantIntegral) (hν : ν.IsDominantIntegral)
    (hτ : C.HasHighestWeight τ μ) (hδ : C.HasHighestWeight δ ν)
    (σ : (M[p]) →ₗ⁅ℂ⁆ Module.End ℂ W) (σ' : (M[q]) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hc : ∀ X Y, Commute (σ X) (σ' Y))
    {w : W} (hw : RowExtremal σ μ.top ν.top w) (hw' : RowExtremal σ' μ.bottom ν.bottom w) :
    ∃ (x : Vᶜ τ) (y : Vᶜ δ) (l : Module.Dual ℂ (Vᶜ τ))
      (F : (Vᶜ δ) →ₗ[ℂ] (Vᶜ τ) ⊗[ℂ] W), l x = 1 ∧ HighestGrade.contract l (F y) = w ∧
      (∀ (D : K) (z : (I) → ℂ),
        unitaryBlockDiagonal (topVelocity C D) (bottomVelocity C D) = diagonal z →
        ∀ v, l (typeLie τ D v) = (∑ j, μ.matrixEntry j * z j) * l v) ∧
      ∀ D v, F (typeLie δ D v) = tensorAction (typeLie τ D)
        (σ (topVelocity C D) + σ' (bottomVelocity C D)) (F v) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨a,b,ha,hb,rfl⟩ := integral_rows hμ
  obtain ⟨c,d,hc',hd,rfl⟩ := integral_rows hν
  obtain ⟨S⟩ := factors_exist C τ
  obtain ⟨T⟩ := factors_exist C δ
  obtain ⟨h₁,h₂⟩ := S.highest hτ
  obtain ⟨h₃,h₄⟩ := T.highest hδ
  obtain ⟨x,y,l,F,hl,hF,hdg,hact⟩ := two_rows_tensor
    (rowLie S.left) (rowLie S.right) (rowLie T.left) (rowLie T.right) σ σ'
    hc ha hb hc' hd (rowLie_irreducible _) (rowLie_irreducible _)
    (rowLie_irreducible _) (rowLie_irreducible _)
    (rowLie_highest h₁) (rowLie_highest h₂) (rowLie_highest h₃) (rowLie_highest h₄)
    (RowExtremal.conditions (a := a) (b := c) hw hc')
    (RowExtremal.conditions (a := b) (b := d) hw' hd)
  refine ⟨S.equiv x,T.equiv y,l.comp S.equiv.symm.toLinearMap,
    transport S.equiv T.equiv F,?_,?_,?_,?_⟩
  · change l (S.equiv.symm (S.equiv x)) = 1
    rw [S.equiv.symm_apply_apply,hl]
  · exact (contract_transport S.equiv T.equiv F l y).trans hF
  · intro D z hz v
    obtain ⟨u,rfl⟩ := S.equiv.surjective v
    obtain ⟨ht,hu⟩ := block_diagonal_split hz
    rw [S.typeLie_apply,ht,hu,sum_matrix_entries]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      rows,Complex.ofReal_intCast]
    exact hdg _ _ u
  intro D
  exact intertwines_transport S.equiv T.equiv F _ _ _ _ _
    (S.typeLie_apply D) (T.typeLie_apply D) (hact (topVelocity C D) (bottomVelocity C D))

end UnitaryPieri

end ClassicalFPP
