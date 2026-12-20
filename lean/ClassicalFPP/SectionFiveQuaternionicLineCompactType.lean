import ClassicalFPP.SectionFiveQuaternionicLineIrreducible
import ClassicalFPP.SectionFiveQuaternionicFiberIrreducible
import ClassicalFPP.IrreducibleRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-! Irreducibility on the original compact line and on the quaternionic multiplicative group. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

/-- The irreducible compact line coefficient on the original quaternionic
isometry group, through its specified norm-one quaternion equivalence. -/
def quaternionicCompactLineCoefficient (k : ℕ) :
    Representation ℂ (endQuaternionUnitaryGroup 1) (Sym[ℂ]^k (ℂ × ℂ)) :=
  (quaternionicUnitSymmetricPower k).comp quaternionicCompactLineEquiv.symm.toMonoidHom

theorem quaternionicCompactLineCoefficient_irreducible (k : ℕ) :
    Representation.IsIrreducible (quaternionicCompactLineCoefficient k) :=
  (irreducible_comp_surjective_iff quaternionicCompactLineEquiv.symm.toMonoidHom
    quaternionicCompactLineEquiv.symm.surjective (quaternionicUnitSymmetricPower k)).mpr
      (quaternionicUnitSymmetricPower_irreducible k)

/-- The original quaternionic inducing coefficient restricts to this
same compact representation for every real exponent. -/
theorem quaternionicLineComplexInducing_compact (k : ℕ) (x : ℝ) :
    (quaternionicLineComplexInducing k x).comp quaternionicCompactLineUnits =
      quaternionicCompactLineCoefficient k := by
  apply MonoidHom.ext
  intro u
  change quaternionicLineComplexInducing k x (quaternionicCompactLineUnits u) = _
  rw [quaternionicLineComplexInducing_eq]
  have hχ : quaternionicReducedNormPower x (quaternionicCompactLineUnits u) = 1 := by
    rw [quaternionicReducedNormPower_apply, quaternionicCompactLineUnits_norm]
    simp
  rw [hχ, one_smul]
  rfl

/-- The quaternionic inducing representation on `Sym^k ℂ²` is irreducible
for every original continuous exponent. -/
theorem quaternionicLineComplexInducing_irreducible (k : ℕ) (x : ℝ) :
    Representation.IsIrreducible (quaternionicLineComplexInducing k x) := by
  letI : Representation.IsIrreducible
      ((quaternionicLineComplexInducing k x).comp quaternionicCompactLineUnits) :=
    (quaternionicLineComplexInducing_compact k x).symm ▸
      quaternionicCompactLineCoefficient_irreducible k
  exact irreducible_of_irreducible_restriction _ quaternionicCompactLineUnits

/-- The prescribed complex coordinate equivalence identifies the
original `Sym^k H` representation with the irreducible coefficient. -/
theorem quaternionicLineInducing_irreducible (k : ℕ) (x : ℝ) :
    Representation.IsIrreducible (quaternionicLineInducing k x) := by
  let e := quaternionicLineCoefficientCoordinates k
  let E : (quaternionicLineInducing k x).Equiv (quaternionicLineComplexInducing k x) :=
    Representation.Equiv.mk e (fun q ↦ by
      apply LinearMap.ext
      intro v
      change e (quaternionicLineInducing k x q v) = e (quaternionicLineInducing k x q
        (e.symm (e v)))
      rw [e.symm_apply_apply])
  exact irreducible_of_equiv E.symm (quaternionicLineComplexInducing_irreducible k x)

end ClassicalFPP.SectionFive
