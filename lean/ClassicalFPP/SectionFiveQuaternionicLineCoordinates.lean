import ClassicalFPP.SectionFiveQuaternionicLineInducing
import ClassicalFPP.SectionFiveQuaternionicCoordinates
import ClassicalFPP.SymmetricPowerLinearEquiv

/-! Identification of the quaternionic inducing coefficient with a symmetric power of ℂ². -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

/-- The defining quaternionic action in the prescribed coordinates
`q ↦ (q.re + I*q.imI, q.imJ - I*q.imK)`. -/
def quaternionicLineComplexNormalized : Representation ℂ ℍˣ (ℂ × ℂ) :=
  quaternionComplexCoordinates.conjRingEquiv.toMonoidHom.comp quaternionicLineNormalizedLeft

theorem quaternionComplexCoordinates_mul (q v : ℍ) :
    quaternionComplexCoordinates (q * v) =
      ((quaternionComplexCoordinates q).1 * (quaternionComplexCoordinates v).1 -
        star (quaternionComplexCoordinates q).2 * (quaternionComplexCoordinates v).2,
       (quaternionComplexCoordinates q).2 * (quaternionComplexCoordinates v).1 +
        star (quaternionComplexCoordinates q).1 * (quaternionComplexCoordinates v).2) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- On norm-one units this is the standard two-dimensional action of
`Sp(1)=SU(2)`, with matrix `[[z,-conj w],[w,conj z]]`. -/
theorem quaternionicLineComplexNormalized_apply_of_norm_one
    (q : ℍˣ) (hq : ‖(q : ℍ)‖ = 1) (v : ℂ × ℂ) :
    quaternionicLineComplexNormalized q v =
      ((quaternionComplexCoordinates (q : ℍ)).1 * v.1 -
        star (quaternionComplexCoordinates (q : ℍ)).2 * v.2,
       (quaternionComplexCoordinates (q : ℍ)).2 * v.1 +
        star (quaternionComplexCoordinates (q : ℍ)).1 * v.2) := by
  change quaternionComplexCoordinates
    (quaternionicLineNormalizedLeft q (quaternionComplexCoordinates.symm v)) = _
  rw [quaternionicLineNormalizedLeft_apply, hq, inv_one, Complex.ofReal_one, one_smul,
    quaternionComplexCoordinates_mul, quaternionComplexCoordinates.apply_symm_apply]

/-- The symmetric power of the normalized defining representation on ℂ². -/
def quaternionicLineComplexSymmetricPower (k : ℕ) :
    Representation ℂ ℍˣ (Sym[ℂ]^k (ℂ × ℂ)) :=
  (exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose

/-- The prescribed coordinate equivalence in every symmetric factor. -/
def quaternionicLineCoefficientCoordinates (k : ℕ) :
    Sym[ℂ]^k ℍ ≃ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ) :=
  symmetricPowerLinearEquiv quaternionComplexCoordinates k

/-- The original inducing representation transported to `Sym^k ℂ²` by
the specified quaternionic coordinate equivalence. -/
def quaternionicLineComplexInducing (k : ℕ) (x : ℝ) :
    Representation ℂ ℍˣ (Sym[ℂ]^k (ℂ × ℂ)) :=
  (quaternionicLineCoefficientCoordinates k).conjRingEquiv.toMonoidHom.comp
    (quaternionicLineInducing k x)

/-- The coordinate equivalence intertwines the original coefficient with
the ordinary symmetric power times the character `Nrd^x`. -/
theorem quaternionicLineCoefficientCoordinates_intertwines
    (k : ℕ) (x : ℝ) (q : ℍˣ) (v : Sym[ℂ]^k ℍ) :
    quaternionicLineCoefficientCoordinates k (quaternionicLineInducing k x q v) =
      quaternionicReducedNormPower x q •
        quaternionicLineComplexSymmetricPower k q (quaternionicLineCoefficientCoordinates k v) := by
  have hE (u : Fin k → ℍ) : quaternionicLineCoefficientCoordinates k
      (SymmetricPower.tprod ℂ u) =
        SymmetricPower.tprod ℂ (quaternionComplexCoordinates ∘ u) :=
    symmetricPowerLinearEquiv_tprod quaternionComplexCoordinates k u
  have he : (quaternionicLineCoefficientCoordinates k).toLinearMap.comp
      (quaternionicLineInducing k x q) =
      (quaternionicReducedNormPower x q • quaternionicLineComplexSymmetricPower k q).comp
        (quaternionicLineCoefficientCoordinates k).toLinearMap := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) ℍ)
    intro u
    change quaternionicLineCoefficientCoordinates k
      (quaternionicLineInducing k x q (SymmetricPower.tprod ℂ u)) =
      quaternionicReducedNormPower x q • quaternionicLineComplexSymmetricPower k q
        (quaternionicLineCoefficientCoordinates k (SymmetricPower.tprod ℂ u))
    rw [quaternionicLineInducing_tprod, map_smul, hE, hE]
    have hσ := (exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec
      q (quaternionComplexCoordinates ∘ u)
    rw [show quaternionicLineComplexSymmetricPower k q
      (SymmetricPower.tprod ℂ (quaternionComplexCoordinates ∘ u)) = _ from hσ]
    congr 2
    funext i
    change quaternionComplexCoordinates (quaternionicLineNormalizedLeft q (u i)) =
      quaternionicLineComplexNormalized q (quaternionComplexCoordinates (u i))
    change _ = quaternionComplexCoordinates (quaternionicLineNormalizedLeft q
      (quaternionComplexCoordinates.symm (quaternionComplexCoordinates (u i))))
    rw [quaternionComplexCoordinates.symm_apply_apply]
  exact LinearMap.congr_fun he v

theorem quaternionicLineComplexInducing_eq (k : ℕ) (x : ℝ) (q : ℍˣ) :
    quaternionicLineComplexInducing k x q =
      quaternionicReducedNormPower x q • quaternionicLineComplexSymmetricPower k q := by
  apply LinearMap.ext
  intro v
  change quaternionicLineCoefficientCoordinates k (quaternionicLineInducing k x q
    ((quaternionicLineCoefficientCoordinates k).symm v)) = _
  rw [quaternionicLineCoefficientCoordinates_intertwines,
    (quaternionicLineCoefficientCoordinates k).apply_symm_apply]
  rfl

end ClassicalFPP.SectionFive
