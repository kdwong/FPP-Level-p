import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCoefficientSupport

/-! Constancy of the squared compact coefficients on equal entries of either row. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}
variable {μ ν : UnitaryWeight p q} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}
  {x : Fin τ.dim → ℂ} {G : PositiveForm (Fin τ.dim → ℂ)} {Q : PositiveForm (Fin σ.dim → ℂ)}
open UnitaryRows

theorem raisedRow_eq {i j : I} (h : raisedRow p q r i = raisedRow p q r j) :
    row p q i = row p q j := by
  cases hr : row p q i <;> cases hs : row p q j <;> cases r <;>
    simp [raisedRow,hr,hs] at h ⊢

theorem raisedRow_ne {i j : I} (h : raisedRow p q r i ≠ raisedRow p q r j) :
    row p q i ≠ row p q j := fun e ↦ h (by rw [raisedRow,raisedRow,e])

theorem highest_entry (d : UnitaryBlockDatum p q) (i : I)
    (hi : raisedRow p q r i = true) :
    d.lowestWeight.matrixEntry i = (d.entry r (d.coordinateBlock i) : ℂ) := by
  let e : Fin p ⊕ Fin q ≃ (I) := finSumFinEquiv
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    have hr : UnitarySection.row p q (e (.inl j)) = false := by
      change Sum.elim (fun _ : Fin p ↦ false) (fun _ : Fin q ↦ true) (e.symm (e (.inl j))) = false
      rw [Equiv.symm_apply_apply]
      rfl
    cases r <;> simp [raisedRow,hr] at hi <;>
      simp [e,UnitaryWeight.matrixEntry,UnitaryBlockDatum.coordinateBlock,
        UnitaryBlockDatum.lowestWeight,UnitaryBlockDatum.entry]
  | inr j =>
    have hr : UnitarySection.row p q (e (.inr j)) = true := by
      change Sum.elim (fun _ : Fin p ↦ false) (fun _ : Fin q ↦ true) (e.symm (e (.inr j))) = true
      rw [Equiv.symm_apply_apply]
      rfl
    cases r <;> simp [raisedRow,hr] at hi <;>
      simp [e,UnitaryWeight.matrixEntry,UnitaryBlockDatum.coordinateBlock,
        UnitaryBlockDatum.lowestWeight,UnitaryBlockDatum.entry]

theorem CompactCoefficients.flat_target
    (h : C.CompactCoefficients σ τ (reverseAdjoint b G Q))
    (he : C.CompactAdjoints σ Q) (hx : C.HighestLine τ μ x)
    {i j v : I} (hi : raisedRow p q r i = true)
    (hj : raisedRow p q r j = true) (hv : raisedRow p q r v = false)
    (hm : μ.matrixEntry i = μ.matrixEntry j) :
    diagonalWeight b G Q x i v = diagonalWeight b G Q x j v := by
  by_cases e : i = j
  · rw [e]
  have hr := raisedRow_eq (hi.trans hj.symm)
  obtain ⟨T,hT⟩ := C.compact_unit i j hr
  obtain ⟨U,hU⟩ := C.compact_unit j i hr.symm
  apply diagonalWeight_target (h T i j hT) (h U j i hU) (he T U i j hT hU)
    (hx.equal_weight T i j hT e hm) (hx.equal_weight U j i hU (Ne.symm e) hm.symm) v
  · intro h; rw [h,hi] at hv; contradiction
  intro h; rw [h,hj] at hv; contradiction

theorem CompactCoefficients.flat_source
    (h : C.CompactCoefficients σ τ (reverseAdjoint b G Q))
    (he : C.CompactAdjoints σ Q) (hx : C.HighestLine τ μ x)
    {i j u : I} (hi : raisedRow p q r i = false)
    (hj : raisedRow p q r j = false) (hu : raisedRow p q r u = true)
    (hm : μ.matrixEntry i = μ.matrixEntry j) :
    diagonalWeight b G Q x u i = diagonalWeight b G Q x u j := by
  by_cases e : i = j
  · rw [e]
  have hr := raisedRow_eq (hi.trans hj.symm)
  obtain ⟨T,hT⟩ := C.compact_unit i j hr
  obtain ⟨U,hU⟩ := C.compact_unit j i hr.symm
  apply diagonalWeight_source (h T i j hT) (h U j i hU) (he T U i j hT hU)
    (hx.equal_weight T i j hT e hm) (hx.equal_weight U j i hU (Ne.symm e) hm.symm) u
  · intro h; rw [h,hi] at hu; contradiction
  intro h; rw [h,hj] at hu; contradiction

end UnitaryMatrixCoordinates

end ClassicalFPP
