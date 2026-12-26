import ClassicalFPP.SectionFiveQuaternionicContentAdjointCoefficients
import ClassicalFPP.SectionFiveQuaternionicContentCompactLeviAlgebra

/-! Equality of the original content stabilizer ideal and the matrix centralizer ideal. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The two ideals have the same quotient criterion over every complex
commutative algebra. -/
theorem originalQuaternionicContentStabilizer_le_ker_iff_centralizer
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (α : Weight p) (β : Weight q) (r : B →ₐ[ℂ] S) :
    originalQuaternionicContentStabilizerIdeal α β ≤ RingHom.ker r.toRingHom ↔
      (quaternionicContentCentralizerHopfIdeal α β).toIdeal ≤
        RingHom.ker r.toRingHom := by
  rw [originalQuaternionicContentStabilizerIdeal_le_ker_iff]
  rw [originalQuaternionicAdjoint_specialize_fixed_iff]
  rw [quaternionicContentCentralizerHopfIdeal_toIdeal]
  exact (matrixCentralizerIdeal_le_ker_iff
    (quaternionicCompactProductMatrix p q) (quaternionicContentMatrix α β) r).symm

private theorem ideal_eq_of_ker_iff {A : Type} [CommRing A] [Algebra ℂ A]
    (I J : Ideal A)
    (h : ∀ (S : Type) [CommRing S] [Algebra ℂ S] (r : A →ₐ[ℂ] S),
      I ≤ RingHom.ker r.toRingHom ↔ J ≤ RingHom.ker r.toRingHom) : I = J := by
  apply le_antisymm
  · let r := Ideal.Quotient.mkₐ ℂ J
    have hJ : J ≤ RingHom.ker r.toRingHom := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hI := (h (A ⧸ J) r).mpr hJ
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hI hx)
  · let r := Ideal.Quotient.mkₐ ℂ I
    have hI : I ≤ RingHom.ker r.toRingHom := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hJ := (h (A ⧸ I) r).mp hI
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hJ hx)

/-- The compact Levi Hopf quotient has precisely the stabilizer ideal of
the original content grading as its underlying ideal. -/
theorem originalQuaternionicContentStabilizerIdeal_eq_centralizer
    (α : Weight p) (β : Weight q) :
    originalQuaternionicContentStabilizerIdeal α β =
      (quaternionicContentCentralizerHopfIdeal α β).toIdeal := by
  apply ideal_eq_of_ker_iff
  intro S _ _ r
  exact originalQuaternionicContentStabilizer_le_ker_iff_centralizer α β r

theorem quaternionicContentCompactLeviRestriction_kernel
    (α : Weight p) (β : Weight q) :
    RingHom.ker (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom.toRingHom =
      originalQuaternionicContentStabilizerIdeal α β := by
  calc
    _ = (quaternionicContentCentralizerHopfIdeal α β).toIdeal :=
      CommHopfAlgCat.mkQuotient_ker (CommHopfAlgCat.of ℂ B)
        (quaternionicContentCentralizerHopfIdeal α β)
    _ = originalQuaternionicContentStabilizerIdeal α β :=
      (originalQuaternionicContentStabilizerIdeal_eq_centralizer α β).symm

theorem quaternionicContentCompactLeviAdjoint_fixes_grading
    (α : Weight p) (β : Weight q) :
    TensorProduct.map LinearMap.id
      (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom.toLinearMap
      ((P).adjoint.coact (quaternionicContentGrading α β)) =
        quaternionicContentGrading α β ⊗ₜ[ℂ]
          (1 : quaternionicContentCompactLeviCoordinateAlgebra α β) := by
  apply (originalQuaternionicContentStabilizerIdeal_le_ker_iff
    α β (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom).mp
  rw [quaternionicContentCompactLeviRestriction_kernel]

end ClassicalFPP.SectionFive
