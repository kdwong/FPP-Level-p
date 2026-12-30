import AlgebraicFPP.UnitaryPrincipalEvaluation
import AlgebraicFPP.TranslatedDifferential
import AlgebraicFPP.Symplectic.BlockEvaluation

/-! The scalar evaluation on the determinant translation of a principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- Common scalar translation on the full block Levi. -/
def leviShift (u : ℝ) : Q.levi →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := (-(u : ℂ)) • (Matrix.traceLinearMap (Fin (p+q)) ℂ ℂ).comp
    (C.lie.toLinearMap.comp Q.levi.incl.toLinearMap)
  map_lie' := by
    intro x y
    change -(u : ℂ) * (C.lie ⁅x.val,y.val⁆).trace = ⁅_,_⁆
    rw [C.lie.map_lie,Ring.lie_def,Matrix.trace_sub,Matrix.trace_mul_comm,
      sub_self,mul_zero,Ring.lie_def,mul_comm,sub_self]

def translated (u : ℝ) (Z : Representations.{0} Q.leviPair) :
    Q.levi →ₗ⁅ℂ⁆ Module.End ℂ Z.V :=
  CompactFactor.shiftedAction Z.action (Q.leviShift u)

theorem translated_apply (u : ℝ) (Z : Representations.{0} Q.leviPair)
    (x : Q.levi) (v : Z.V) :
    Q.translated u Z x v = Z.action x v + (-(u : ℂ) * (C.lie x.val).trace) • v := rfl

/-- The ordinary evaluation after a common determinant translation.
The scalar translation changes the eigenvalue and leaves the
commutant unchanged. -/
theorem translated_evaluation (u : ℝ) (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    ∃ f : Module.Dual ℂ Z.V,
      (∀ (x : Q.levi) (b : Q.borel), x.val = b.val → ∀ v,
        f (Q.translated u Z x v) =
          (Q.inducingDifferential b - (u : ℂ) * (C.lie x.val).trace) * f v) ∧
      ∀ T : Module.End ℂ Z.V, (∀ x v, T (Q.translated u Z x v) = Q.translated u Z x (T v)) →
        (∀ v, f (T v) = 0) → T = 0 := by
  obtain ⟨W,a,hW,ha,hsep⟩ := Q.principal_evaluation Z hZ
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hW.1
  let f := e.symm.toLinearMap.comp a
  refine ⟨f,?_,?_⟩
  · intro x b hx v
    have he : x = LieSubalgebra.inclusion Q.borel_le b := Subtype.ext hx
    have h : f (Z.action x v) = Q.inducingDifferential b • f v := by
      rw [he]
      change e.symm (a (Z.action _ v)) = _ • e.symm (a v)
      rw [ha,hW.2.1,map_smul]
      rfl
    rw [Q.translated_apply,map_add,map_smul,h,smul_eq_mul,smul_eq_mul]
    ring
  intro T ht h₀
  apply hsep
  · intro x v
    have h := ht x v
    rw [Q.translated_apply,Q.translated_apply,map_add,map_smul] at h
    exact add_right_cancel h
  intro v
  apply e.symm.injective
  rw [map_zero]
  exact h₀ v

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
