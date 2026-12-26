import ClassicalFPP.SectionFourCentralOrdinaryCommonPair
import ClassicalFPP.SectionFourCentralOrdinaryCompactKernel

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open CategoryTheory LieAlgebra Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

private theorem quotientMapOfLe_ker_as_image
    (H : CommHopfAlgCat ℝ) {I J : TauCeti.HopfIdeal ℝ H}
    (hIJ : I ≤ J) :
    RingHom.ker (CommHopfAlgCat.quotientMapOfLe H hIJ).hom.toAlgHom.toRingHom =
      Ideal.map (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom.toRingHom J.toIdeal := by
  let qI := CommHopfAlgCat.mkQuotient H I
  let qIJ := CommHopfAlgCat.quotientMapOfLe H hIJ
  have hs : Function.Surjective qI.hom :=
    CommHopfAlgCat.mkQuotient_surjective H I
  have hcomp : qIJ.hom.toAlgHom.toRingHom.comp qI.hom.toAlgHom.toRingHom =
      (CommHopfAlgCat.mkQuotient H J).hom.toAlgHom.toRingHom := by
    apply RingHom.ext
    intro x
    exact CommHopfAlgCat.quotientMapOfLe_mk H hIJ x
  change RingHom.ker qIJ.hom.toAlgHom.toRingHom =
    Ideal.map qI.hom.toAlgHom.toRingHom J.toIdeal
  calc
    RingHom.ker qIJ.hom.toAlgHom.toRingHom =
        Ideal.map qI.hom.toAlgHom.toRingHom
          (Ideal.comap qI.hom.toAlgHom.toRingHom
            (RingHom.ker qIJ.hom.toAlgHom.toRingHom)) := by
      exact (Ideal.map_comap_of_surjective _ hs _).symm
    _ = Ideal.map qI.hom.toAlgHom.toRingHom J.toIdeal := by
      congr 1
      rw [RingHom.comap_ker, hcomp]
      exact CommHopfAlgCat.mkQuotient_ker H J

theorem quotientMapOfLe_join_kernel
    (H : CommHopfAlgCat ℝ) {I J K : TauCeti.HopfIdeal ℝ H}
    (hIJ : I ≤ J) (hIK : I ≤ K) :
    RingHom.ker (CommHopfAlgCat.quotientMapOfLe H
      (hIJ.trans le_sup_left : I ≤ J ⊔ K)).hom.toAlgHom.toRingHom =
      RingHom.ker (CommHopfAlgCat.quotientMapOfLe H hIJ).hom.toAlgHom.toRingHom ⊔
        RingHom.ker (CommHopfAlgCat.quotientMapOfLe H hIK).hom.toAlgHom.toRingHom := by
  rw [quotientMapOfLe_ker_as_image H (hIJ.trans le_sup_left),
    quotientMapOfLe_ker_as_image H hIJ,
    quotientMapOfLe_ker_as_image H hIK,
    TauCeti.HopfIdeal.sup_toIdeal, Ideal.map_sup]

/-- The full common compact stabilizer is cut out inside the original
compact group by the join of the split and compact-grading restriction
kernels, retaining every component of the intersection. -/
theorem centralOriginalCommonCompactRestriction_kernel
    {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ) :
    RingHom.ker (centralOriginalCommonCompactRestriction s hs μ).hom.toAlgHom.toRingHom =
      RingHom.ker (centralOriginalOrdinaryCompactRestriction s hs).hom.toAlgHom.toRingHom ⊔
        RingHom.ker (compactLeviRestriction n (signedContent μ)).hom.toAlgHom.toRingHom := by
  exact quotientMapOfLe_join_kernel (coordinateHopfAlgebra ℝ (n + n))
    (le_sup_left : compactSymplecticHopfIdeal n ≤
      centralOriginalOrdinaryCompactHopfIdeal s hs)
    (le_sup_left : compactSymplecticHopfIdeal n ≤
      compactLeviHopfIdeal n (signedContent μ))

private theorem complexified_ker_as_image
    {C D : Type} [CommRing C] [HopfAlgebra ℝ C]
    [CommRing D] [HopfAlgebra ℝ D]
    (f : C →ₐc[ℝ] D) (hf : Function.Surjective f) :
    RingHom.ker (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f).toAlgHom.toRingHom =
      Ideal.map (Algebra.TensorProduct.includeRight : C →ₐ[ℝ] ℂ ⊗[ℝ] C)
        (RingHom.ker f.toAlgHom.toRingHom) := by
  have hmap :
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f).toAlgHom.toRingHom =
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f.toAlgHom).toRingHom := by
    rfl
  rw [hmap]
  exact Algebra.TensorProduct.lTensor_ker (A := ℂ) f.toAlgHom hf

/-- The complexified common compact restriction has exactly the sum of
the two adjoint fixing ideals as its kernel. -/
theorem centralOriginalCommonComplexRestriction_kernel
    {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ) :
    RingHom.ker (centralOriginalCommonComplexRestriction s hs μ).toAlgHom.toRingHom =
      OrdinaryInduction.SRV.vectorFixingIdeal
          ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
          (centralRegularComplexSplit s hs) ⊔
        OrdinaryInduction.SRV.vectorFixingIdeal
          ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
          (originalNativeParameterElement n (signedContent μ)) := by
  have hc := complexified_ker_as_image
    (centralOriginalCommonCompactRestriction s hs μ).hom
    (centralOriginalCommonCompactRestriction_surjective s hs μ)
  have ho := complexified_ker_as_image
    (centralOriginalOrdinaryCompactRestriction s hs).hom
    (centralOriginalOrdinaryCompactRestriction_surjective s hs)
  have hl := complexified_ker_as_image
    (compactLeviRestriction n (signedContent μ)).hom
    (compactLeviRestriction_surjective n (signedContent μ))
  rw [centralOriginalCommonCompactRestriction_kernel, Ideal.map_sup] at hc
  rw [← ho, ← hl] at hc
  change RingHom.ker (centralOriginalCommonComplexRestriction s hs μ).toAlgHom.toRingHom =
    RingHom.ker (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom.toRingHom ⊔
      RingHom.ker (compactLeviComplexRestriction n (signedContent μ)).toAlgHom.toRingHom at hc
  rw [centralOriginalOrdinaryComplexRestriction_kernel s hs,
    compactLeviComplexRestriction_kernel n (signedContent μ)] at hc
  exact hc

end ClassicalFPP.SectionFour
