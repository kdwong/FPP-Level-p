import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactBlockGrading
import AlgebraicFPP.DiagonalProjection

/-! Parabolic, Levi, nilradical and projection in the original basis. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV BlockInductionCoordinates
namespace BlockRestrictions
variable {s : d.StandardSplitBasis} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (W : C.BlockRestrictions d s.matrix B D)
variable [FiniteDimensional ℂ g]
local notation "H" => blockElement C d
local notation "L₀" => OrdinaryInduction.SRV.elementCentralizer (H)
local notation "U" => nonnegativeAdjointSubalgebra (H)
local notation "N" => adjointGradingRadical (H)

theorem block_diagonal :
    C.lie.toLieHom (H) = diagonal (fun i ↦ (blockHeight d i : ℂ)) :=
  blockElement_entries

theorem block_equal (i j : Fin (p+q)) :
    blockHeight d i = blockHeight d j ↔ d.coordinateBlock i = d.coordinateBlock j := by
  unfold blockHeight
  rw [Nat.cast_inj,Fin.val_inj]

theorem parabolic_entries (x : g) :
    x ∈ U ↔ ∀ i j, d.coordinateBlock i < d.coordinateBlock j → C.lie x i j = 0 := by
  rw [MatrixResolution.nonnegative_entries (L := C.lie.toLieHom) C.lie.injective
    (block_diagonal (C := C) (d := d))]
  simp only [height_le]
  <;> rfl

theorem levi_entries (x : g) :
    x ∈ L₀ ↔ ∀ i j, d.coordinateBlock i ≠ d.coordinateBlock j → C.lie x i j = 0 := by
  rw [MatrixResolution.centralizer_entries (L := C.lie.toLieHom) C.lie.injective
    (block_diagonal (C := C) (d := d))]
  simp only [ne_eq,block_equal]
  <;> rfl

theorem radical_entries (x : g) :
    x ∈ N ↔ ∀ i j, ¬ d.coordinateBlock j < d.coordinateBlock i → C.lie x i j = 0 := by
  rw [MatrixResolution.radical_entries (L := C.lie.toLieHom) C.lie.injective
    (block_diagonal (C := C) (d := d))]
  simp only [height_le]
  <;> rfl

theorem block_span :
    (⨆ z : ℂ, (ad ℂ g (H)).eigenspace z) = ⊤ :=
  (MatrixResolution.coordinateAxes_grading (block_diagonal (C := C) (d := d))).span
    (L := C.lie.toLieHom) C.lie.injective

theorem block_real :
    ∀ z : ℂ, ∀ x : g, x ≠ 0 → ⁅(H),x⁆ = z • x → z.im = 0 :=
  (MatrixResolution.coordinateAxes_grading (block_diagonal (C := C) (d := d))).real
    (L := C.lie.toLieHom) C.lie.injective

theorem projection_entries (x : U) (i j : Fin (p+q)) :
    C.lie (adjointGradingLeviProjection (H) (block_span (C := C) (d := d)) (block_real (C := C) (d := d)) x).val i j =
      if d.coordinateBlock i = d.coordinateBlock j then C.lie x.val i j else 0 := by
  have he := MatrixResolution.projection_entries (L := C.lie.toLieHom) C.lie.injective
    (block_diagonal (C := C) (d := d)) (block_span (C := C) (d := d)) (block_real (C := C) (d := d)) x i j
  simp only [block_equal] at he
  exact he

end BlockRestrictions

end UnitaryMatrixCoordinates

end ClassicalFPP
