import ClassicalFPP.SectionFiveQuaternionicLieCentralizer

/-! Evaluation and the universal commutation equation for the actual centralizer quotient. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private def centralizerQuotientLift {T S : Type*} [CommRing T] [HopfAlgebra ℂ T]
    [CommRing S] [Algebra ℂ S] (J : TauCeti.HopfIdeal ℂ T) (f : T →ₐ[ℂ] S)
    (hf : J.toIdeal ≤ RingHom.ker f.toRingHom) :
    CommHopfAlgCat.quotient (CommHopfAlgCat.of ℂ T) J →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ J.toIdeal f (fun _ hx ↦ hf hx)

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "M" => quaternionicCompactProductMatrix p q
local notation "E" => quaternionicSymplecticComplexification ε hε

def quaternionicLieCentralizerEval (v₀ : G) {S : Type} [CommRing S] [Algebra ℂ S]
    (f : Coord →ₐ[ℂ] S)
    (hf : Commute ((M).map f.toRingHom) (((E) v₀).val.map (algebraMap ℂ S))) :
    quaternionicLieCentralizerCoordinateAlgebra p q v₀ →ₐ[ℂ] S :=
  centralizerQuotientLift (T := Coord) (S := S) (quaternionicLieCentralizerHopfIdeal p q v₀) f
    ((quaternionicLieCentralizerHopfIdeal_toIdeal p q v₀).le.trans
      ((matrixCentralizerIdeal_le_ker_iff M ((E) v₀).val f).mpr hf))

theorem quaternionicLieCentralizerEval_comp (v₀ : G) {S : Type} [CommRing S] [Algebra ℂ S]
    (f : Coord →ₐ[ℂ] S)
    (hf : Commute ((M).map f.toRingHom) (((E) v₀).val.map (algebraMap ℂ S))) :
    (quaternionicLieCentralizerEval p q v₀ f hf).comp
      (quaternionicLieCentralizerRestriction p q v₀).hom.toAlgHom = f := by
  apply AlgHom.ext
  intro a
  rfl

theorem quaternionicLieCentralizerUniversal_commutes (v₀ : G) :
    Commute ((M).map (quaternionicLieCentralizerRestriction p q v₀).hom.toAlgHom.toRingHom)
      (((E) v₀).val.map (algebraMap ℂ (quaternionicLieCentralizerCoordinateAlgebra p q v₀))) := by
  apply (matrixCentralizerIdeal_le_ker_iff M ((E) v₀).val
    (quaternionicLieCentralizerRestriction p q v₀).hom.toAlgHom).mp
  apply (quaternionicLieCentralizerHopfIdeal_toIdeal p q v₀).symm.le.trans
  exact (CommHopfAlgCat.mkQuotient_ker (CommHopfAlgCat.of ℂ Coord)
    (quaternionicLieCentralizerHopfIdeal p q v₀)).symm.le

end ClassicalFPP.SectionFive
