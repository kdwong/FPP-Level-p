import ClassicalFPP.SectionFourCentralNonzeroCompactTrivial
import ClassicalFPP.SectionFourCentralOrdinaryCommonPair

/-! The residual subgroup when every ordinary factor is a plane. -/

noncomputable section
open Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem point_eq_counit_of_surjective_restriction
    {A B : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] (r : A →ₐc[ℂ] B)
    (hr : Function.Surjective r) (p : B →ₐ[ℂ] ℂ)
    (h : p.comp r.toAlgHom = Bialgebra.counitAlgHom ℂ A) :
    p = Bialgebra.counitAlgHom ℂ B := by
  ext b
  obtain ⟨a, rfl⟩ := hr b
  exact (AlgHom.congr_fun h a).trans (CoalgHomClass.counit_comp_apply r a).symm

private theorem matrixPoint_comp
    {A B X Y : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B]
    (M : Matrix X Y A) (f : A →ₐc[ℂ] B) (p : B →ₐ[ℂ] ℂ) :
    (M.map f).map p = M.map (p.comp f.toAlgHom) := rfl

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (mu : Fin n → ℤ)
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "R" => centralOriginalCommonComplexRestriction s hs mu

/-- If there are no ordinary line factors, a compact point with identity
on every paired plane is the identity of the full common compact group. -/
theorem centralCommon_noLines_point_eq_counit
    (hn : n = 2 * s) (p : T →ₐ[ℂ] ℂ)
    (hpaired : ∀ q : Fin (n - s), q.val < s →
      (centralOrdinaryComplexFiberCoefficient s hs q).map
        (p.comp (rho).toAlgHom) = 1) :
    p = Bialgebra.counitAlgHom ℂ T := by
  obtain ⟨U, hU⟩ := centralOrdinaryCompactComplexFiberPoint_surjective s hs
    (p.comp (rho).toAlgHom)
  have hplanes := pairedFiber_identity_of_point s hs (p.comp (rho).toAlgHom) U hU hpaired
  let eps := (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag
  have heps (i : Fin n) : eps i = 1 :=
    pairedAxis_sign_one s hs U hplanes i (by omega)
  have hdiag : Matrix.fromBlocks (Matrix.diagonal eps) 0 0 (Matrix.diagonal eps) =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
    ext (i | i) (k | k) <;>
      simp [Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply, heps]
  have hfull := (centralCommon_residual_point_matrix mu hs p U hU hplanes).trans hdiag
  have hm : (compactComplexDefiningMatrix n).map (p.comp (R).toAlgHom) = 1 :=
    (matrixPoint_comp (compactComplexDefiningMatrix n) (R) p).symm.trans hfull
  have hc : (compactComplexDefiningMatrix n).map
      (Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) = 1 := by
    ext i k
    exact compactComplexDefiningMatrix_counit n i k
  exact point_eq_counit_of_surjective_restriction (R)
    (centralOriginalCommonComplexRestriction_surjective s hs mu) p
    (compactComplexCoordinate_ext n (hm.trans hc.symm))

/-- In the same case every rational representation is fixed at every
such point. This includes the actual compensated fine representation. -/
theorem centralCommon_noLines_atPoint
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ T V)
    (hn : n = 2 * s) (p : T →ₐ[ℂ] ℂ)
    (hpaired : ∀ q : Fin (n - s), q.val < s →
      (centralOrdinaryComplexFiberCoefficient s hs q).map
        (p.comp (rho).toAlgHom) = 1) (v : V) : atPoint p d v = v := by
  have hp := centralCommon_noLines_point_eq_counit s hs mu hn p hpaired
  have hc : atPoint (Bialgebra.counitAlgHom ℂ T) d v = v := by
    letI := d
    exact counit_component v
  exact (congrArg (fun p : T →ₐ[ℂ] ℂ ↦ atPoint p d v) hp).trans hc

end ClassicalFPP.SectionFour
