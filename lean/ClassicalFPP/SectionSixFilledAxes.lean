import ClassicalFPP.SectionSixExteriorLift
import ClassicalFPP.SectionSixAxisDetection
import ClassicalFPP.SectionSixHarmonicColumns

/-! Inserting the positive isotropic vectors of the prescribed planes. -/

noncomputable section
open Module ClassicalFPP.LieCochain
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

namespace IntegralDatum
variable (R : IntegralDatum)

/-- The small defining representation, with one positive and one
negative isotropic vector on each plane. -/
abbrev SmallSpace := R.Axis → ℂ

def includeLines : (Fin R.f → ℂ) →ₗ[ℂ] R.SmallSpace where
  toFun v := Sum.elim (fun _ ↦ 0) v
  map_add' v w := by funext a; cases a <;> simp
  map_smul' c v := by funext a; cases a <;> simp

theorem includeLines_basis (i : Fin R.f) :
    R.includeLines (Pi.basisFun ℂ _ i) = Pi.basisFun ℂ _ (R.realAxis i) := by
  funext a
  cases a <;> simp [includeLines, Pi.basisFun_apply, Pi.single_apply, realAxis]

def lineDual (i : Fin R.f) : Dual ℂ R.SmallSpace :=
  (Pi.basisFun ℂ _).coord (R.realAxis i)

theorem lineDual_comp (i : Fin R.f) :
    (R.lineDual i).comp R.includeLines = (Pi.basisFun ℂ _).coord i := by
  apply LinearMap.ext
  intro v
  simp [lineDual, Basis.coord_apply, includeLines, realAxis]

def isotropicBasis (i : Fin R.r) : R.SmallSpace := Pi.basisFun ℂ _ (R.plusAxis i)

theorem isotropic_independent : LinearIndependent ℂ R.isotropicBasis :=
  (Pi.basisFun ℂ _).linearIndependent.comp R.plusAxis R.plusAxis.injective

/-- The exterior tensor of all positive plane vectors. The empty
product is allowed. -/
def planes : ⋀[ℂ]^R.r R.SmallSpace :=
  exteriorPower.ιMulti_family ℂ R.r R.isotropicBasis ⟨Finset.univ, Finset.card_fin _⟩

theorem planes_ne_zero : R.planes ≠ 0 :=
  (exteriorPower.ιMulti_family_linearIndependent_field R.r R.isotropic_independent).ne_zero _

private theorem contract_planes {W : Type} [AddCommGroup W] [Module ℂ W] {r : ℕ}
    (f : Dual ℂ W) (v : Fin r → W) (hf : ∀ i, f (v i) = 0) (x : W) :
    exteriorContraction f r (exteriorInsertion x r (exteriorPower.ιMulti ℂ r v)) =
      f x • exteriorPower.ιMulti ℂ r v := by
  cases r with
  | zero => exact exteriorContraction_insertion_zero f x _
  | succ r =>
    rw [exteriorContraction_insertion, exteriorContraction_apply]
    simp only [hf, zero_smul, smul_zero, Finset.sum_const_zero, map_zero, sub_zero]

theorem lineDual_planes (i : Fin R.f) (x : R.SmallSpace) :
    exteriorContraction (R.lineDual i) R.r (exteriorInsertion x R.r R.planes) =
      R.lineDual i x • R.planes := by
  unfold planes exteriorPower.ιMulti_family
  apply contract_planes
  intro j
  simp [Function.comp_apply, lineDual, isotropicBasis, Basis.coord_apply, plusAxis, realAxis]

def fill (n : ℕ) : (⋀[ℂ]^n (Fin R.f → ℂ)) →ₗ[ℂ] ⋀[ℂ]^(R.r + n) R.SmallSpace :=
  fillColumn R.includeLines R.planes n

theorem fill_injective (n : ℕ) : Function.Injective (R.fill n) :=
  fillColumn_injective R.includeLines R.planes (Pi.basisFun ℂ _) R.planes_ne_zero
    R.lineDual R.lineDual_comp R.lineDual_planes n

theorem fill_insert (i : Fin R.f) {n : ℕ} (u : ⋀[ℂ]^n (Fin R.f → ℂ)) :
    exteriorInsertion (Pi.basisFun ℂ _ (R.realAxis i)) (R.r + n) (R.fill n u) =
      R.fill (n + 1) (exteriorInsertion (Pi.basisFun ℂ _ i) n u) := by
  rw [← includeLines_basis]
  exact (fillColumn_insert R.includeLines R.planes _ _).symm

theorem fill_contract (i : Fin R.f) {n : ℕ} (u : ⋀[ℂ]^(n + 1) (Fin R.f → ℂ)) :
    exteriorContraction (R.lineDual i) (R.r + n) (R.fill (n + 1) u) =
      R.fill n (exteriorContraction ((Pi.basisFun ℂ _).coord i) n u) := by
  rw [← lineDual_comp]
  exact fillColumn_contract R.includeLines R.planes _ (R.lineDual_planes i) n u

end IntegralDatum
end ClassicalFPP.SectionSix
