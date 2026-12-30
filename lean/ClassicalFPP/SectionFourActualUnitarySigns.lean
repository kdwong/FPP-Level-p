import ClassicalFPP.SectionFourActualUnitaryWitness
import ClassicalFPP.CompactTypeExistence

/-! Explicit opposite-sign vectors in the full compact isotypic spaces
of the actual unitary module. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- Positivity on the occurring base compact type and an actual
negative vector of a prescribed shifted type supply explicit vectors of opposite signs.
The positive vector is obtained from occurrence of the base type. -/
theorem actualUnitary_shift_sign_vectors
    (Y : Representations.{u} P) (H : Y.InvariantHermitianForm F.conjugation)
    (μ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y H μ)
    (hw : F.NegativeOnModule Y H (μ.shift ε i j)) :
    ∃ (hμ : μ.IsDominantIntegral) (hshift : (μ.shift ε i j).IsDominantIntegral),
      ∃ u ∈ (F.compactType μ hμ).isotypic Y.coaction,
      ∃ v ∈ (F.compactType (μ.shift ε i j) hshift).isotypic Y.coaction,
        0 < (H.toForm u u).re ∧ (H.toForm v v).re < 0 ∧
          (H.toForm u u).re * (H.toForm v v).re < 0 := by
  obtain ⟨hμ, hocc, hpositive⟩ := hpos
  let S := (F.compactType μ hμ).isotypic Y.coaction
  letI : Nontrivial S := (F.compactType μ hμ).isotypic_nontrivial_of_occurs Y.coaction hocc
  obtain ⟨u, hu⟩ := exists_ne (0 : S)
  have hu0 : u.val ≠ 0 := fun hz ↦ hu (Subtype.ext hz)
  have hpu : 0 < (H.toForm u.val u.val).re := hpositive u.val u.property hu0
  obtain ⟨hshift, v, hv, hnv⟩ := hw
  exact ⟨hμ, hshift, u.val, u.property, v, hv, hpu, hnv, mul_neg_of_pos_of_neg hpu hnv⟩

/-- Positivity on the occurring base compact type and an actual
directional negative witness supply explicit vectors of opposite signs.
The positive vector is obtained from occurrence of the base type. -/
theorem actualUnitary_directional_sign_vectors
    (Y : Representations.{u} P) (H : Y.InvariantHermitianForm F.conjugation)
    (μ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y H μ)
    (hw : F.DirectionalWitnessOnModule Y H μ ε i j) :
    ∃ (hμ : μ.IsDominantIntegral) (hshift : (μ.shift ε i j).IsDominantIntegral),
      ∃ u ∈ (F.compactType μ hμ).isotypic Y.coaction,
      ∃ v ∈ (F.compactType (μ.shift ε i j) hshift).isotypic Y.coaction,
        0 < (H.toForm u u).re ∧ (H.toForm v v).re < 0 ∧
          (H.toForm u u).re * (H.toForm v v).re < 0 :=
  actualUnitary_shift_sign_vectors F Y H μ ε i j hpos hw.1

/-- The invariant form on the actual module is indefinite on the sum
of the full base and directional compact isotypic spaces. -/
theorem actualUnitary_directional_indefinite_isotypic_sum
    (Y : Representations.{u} P) (H : Y.InvariantHermitianForm F.conjugation)
    (μ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y H μ)
    (hw : F.DirectionalWitnessOnModule Y H μ ε i j) :
    ∃ (hμ : μ.IsDominantIntegral) (hshift : (μ.shift ε i j).IsDominantIntegral),
      IndefiniteOn H.toForm ((F.compactType μ hμ).isotypic Y.coaction ⊔
        (F.compactType (μ.shift ε i j) hshift).isotypic Y.coaction) := by
  obtain ⟨hμ, hshift, u, hu, v, hv, hp, hn, _⟩ :=
    actualUnitary_directional_sign_vectors F Y H μ ε i j hpos hw
  exact ⟨hμ, hshift, u, Submodule.mem_sup_left hu, v, Submodule.mem_sup_right hv, hp, hn⟩

end ClassicalFPP.SectionFour
