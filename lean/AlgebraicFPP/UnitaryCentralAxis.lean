import AlgebraicFPP.UnitaryPrincipalEvaluation
import AlgebraicFPP.UnitaryBlockWeights
import AlgebraicFPP.UnitaryAngularMatrix
import AlgebraicFPP.Symplectic.BlockEvaluation

/-! The scalar center of every unitary block on the full principal series. -/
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

/-- On the full principal series, a central element in the Borel
acts by the scalar of its inducing character. -/
theorem scalar_on_series (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (X : Q.levi) (hx : X.val ∈ Q.borel) (hc : ∀ y : Q.levi, ⁅X,y⁆ = 0) :
    ∀ v, Z.action X v = Q.inducingDifferential ⟨X.val,hx⟩ • v := by
  let b : Q.borel := ⟨X.val,hx⟩
  let c := Q.inducingDifferential b
  obtain ⟨W,f,hW,hf,hsep⟩ := Q.principal_evaluation Z hZ
  have h : Z.action X - c • (LinearMap.id : Module.End ℂ Z.V) = 0 := by
    apply hsep
    · intro y v
      change Z.action X (Z.action y v) - c • Z.action y v =
        Z.action y (Z.action X v - c • v)
      have he : Z.action X * Z.action y = Z.action y * Z.action X := by
        apply sub_eq_zero.mp
        rw [← Ring.lie_def,← Z.action.map_lie,hc,map_zero]
      rw [map_sub,map_smul]
      exact congrArg (fun z ↦ z - c • Z.action y v) (LinearMap.congr_fun he v)
    intro v
    change f (Z.action (LieSubalgebra.inclusion Q.borel_le b) v - c • v) = 0
    rw [map_sub,hf,hW.2.1,map_smul,sub_eq_zero]
    rfl
  exact fun v ↦ LinearMap.congr_fun (sub_eq_zero.mp h) v

/-- The diagonal identity of each labelled block is central in the
Levi and lies in the Borel chosen for ordinary induction. -/
theorem central_axis (k : Fin d.length) :
    ∃ X : Q.levi, C.lie X.val = diagonal (d.centralAxis k) ∧
      X.val ∈ Q.borel ∧ ∀ y : Q.levi, ⁅X,y⁆ = 0 := by
  let x := C.lie.symm (diagonal (d.centralAxis k))
  have he : C.lie x = diagonal (d.centralAxis k) := C.lie.apply_symm_apply _
  have hx : x ∈ Q.levi := by
    rw [Q.levi_entries,he]
    exact fun _ _ h ↦ diagonal_apply_ne _ (fun e ↦ h (congrArg d.coordinateBlock e))
  refine ⟨⟨x,hx⟩,he,(Q.borel_entries x).mpr ⟨hx,?_⟩,?_⟩
  · intro i j h
    rw [he]
    unfold UnitaryBlockDatum.centralAxis
    rw [Q.conjugate_block_scalar (fun l ↦ if l = k then 1 else 0)]
    exact diagonal_apply_ne _ (fun e ↦ by subst j; exact lt_irrefl _ h)
  intro y
  apply Subtype.ext
  change ⁅x,y.val⁆ = 0
  apply C.lie.injective
  change C.lie ⁅x,y.val⁆ = C.lie 0
  rw [C.lie.map_lie,map_zero,he,Ring.lie_def,sub_eq_zero]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : d.coordinateBlock i = d.coordinateBlock j
  · rw [UnitaryBlockDatum.centralAxis,UnitaryBlockDatum.centralAxis,h,mul_comm]
  rw [(Q.levi_entries _).mp y.property _ _ h,mul_zero,zero_mul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
