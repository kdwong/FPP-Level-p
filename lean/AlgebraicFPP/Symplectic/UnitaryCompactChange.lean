import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.UnitaryPairChange
import ClassicalFPP.UnitaryBlockInduction

/-! The two compact subgroups in block induction have the same defining
ideals in either set of unitary coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm


private theorem compact_entry_change (x : UnitaryCompactCoordinateAlgebra p q) :
    (φ) (C.compact.coordinate.symm x) = D.compact.coordinate.symm x :=
  congrArg D.compact.coordinate.symm (C.compact.coordinate.apply_symm_apply x)

theorem change_coordinateMatrix (i k : Fin (p+q)) :
    (φ) (C.compactCoordinateMatrix i k) = D.compactCoordinateMatrix i k := by
  unfold compactCoordinateMatrix
  simp only [Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm k
  · exact compact_entry_change C D _
  · exact map_zero (φ)
  · exact map_zero (φ)
  · exact compact_entry_change C D _

theorem change_splitMatrix (s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ)
    (i k : Fin (p+q)) :
    (φ) (C.splitCompactMatrix s i k) = D.splitCompactMatrix s i k := by
  simp only [splitCompactMatrix, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
    AlgHomClass.commutes, change_coordinateMatrix C D]

private theorem span_entries {U V : Type} [CommRing U] [CommRing V]
    (a : U →+* V) {I : Type} (r : I → I → Prop) (x : Matrix I I U) (y : Matrix I I V)
    (h : ∀ i k, a (x i k) = y i k) :
    Ideal.map a (Ideal.span {z | ∃ i k, r i k ∧ z = x i k}) =
      Ideal.span {z | ∃ i k, r i k ∧ z = y i k} := by
  rw [Ideal.map_span]
  apply congrArg (Ideal.span : Set V → Ideal V)
  ext z
  constructor
  · rintro ⟨_,⟨i,k,hik,rfl⟩,rfl⟩
    exact ⟨i,k,hik,h i k⟩
  · rintro ⟨i,k,hik,rfl⟩
    exact ⟨x i k,⟨i,k,hik,rfl⟩,h i k⟩

local notation "φ₁" => ((φ).toAlgEquiv.toRingEquiv : (A₀) →+* (B₀))

theorem change_blockIdeal (d : UnitaryBlockDatum p q) :
    Ideal.map (φ₁) (C.blockCompactIdeal d) = D.blockCompactIdeal d :=
  span_entries (φ₁) (fun i k ↦ d.coordinateBlock i ≠ d.coordinateBlock k)
    C.compactCoordinateMatrix D.compactCoordinateMatrix (C.change_coordinateMatrix D)

theorem change_splitIdeal (d : UnitaryBlockDatum p q)
    (s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ) :
    Ideal.map (φ₁) (C.splitCompactIdeal d s) = D.splitCompactIdeal d s := by
  unfold splitCompactIdeal
  rw [Ideal.map_sup,change_blockIdeal]
  exact congrArg (fun I ↦ D.blockCompactIdeal d ⊔ I)
    (span_entries (φ₁) (fun i k ↦ i ≠ k)
      (C.splitCompactMatrix s) (D.splitCompactMatrix s) (C.change_splitMatrix D s))

theorem change_kernel {U V T : Type} [CommRing U] [HopfAlgebra ℂ U] [CommRing V]
    [HopfAlgebra ℂ V] [CommRing T] [HopfAlgebra ℂ T] (a : U ≃ₐc[ℂ] V)
    (r : U →ₐc[ℂ] T) (s : V →ₐc[ℂ] T) (he : ∀ x, s x = r (a.symm x))
    {J : Ideal U} {K : Ideal V} (hr : RingHom.ker r.toAlgHom.toRingHom = J)
    (hk : Ideal.map (a.toAlgEquiv.toRingEquiv : U →+* V) J = K) :
    RingHom.ker s.toAlgHom.toRingHom = K := by
  rw [← hk,← hr,Ideal.map_comap_of_equiv]
  ext x
  change s x = 0 ↔ r (a.symm x) = 0
  rw [he]

end ClassicalFPP.UnitaryMatrixCoordinates
