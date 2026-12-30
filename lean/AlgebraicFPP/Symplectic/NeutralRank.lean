import SharedGK.Subquotients.Multiplicities

/-! Invariance of the rank on a multiplicity space in a commutative square. -/
noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFive.QuaternionicRay

theorem postcompose_rank {A : Type} [CommRing A] [Bialgebra ℂ A]
    (hred : IsLinearlyReductive.{0} A) {X Y U V W : Type}
    [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ A X]
    [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ A Y]
    [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
    [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ A W]
    [FiniteDimensional ℂ W]
    (q₀ : TauCeti.Comodule.Hom ℂ A X Y)
    (q : TauCeti.Comodule.Hom ℂ A U V)
    (a : TauCeti.Comodule.Hom ℂ A X U)
    (k : TauCeti.Comodule.Hom ℂ A Y V)
    (ha : Function.Bijective a) (hk : Function.Bijective k)
    (h : ∀ z, k (q₀ z) = q (a z)) :
    Module.finrank ℂ (RationalComodule.postcompose (U := W) q).range =
      Module.finrank ℂ (RationalComodule.postcompose (U := W) q₀).range := by
  let A := RationalComodule.postcompose (U := W) q₀
  let B := RationalComodule.postcompose (U := W) q
  let R := LinearEquiv.ofBijective (RationalComodule.postcompose (U := W) a)
    ⟨RationalComodule.postcompose_injective a ha.1,
      RationalComodule.postcompose_surjective hred a ha.2⟩
  let T := LinearEquiv.ofBijective (RationalComodule.postcompose (U := W) k)
    ⟨RationalComodule.postcompose_injective k hk.1,
      RationalComodule.postcompose_surjective hred k hk.2⟩
  have hComm : T.toLinearMap.comp A = B.comp R.toLinearMap :=
    LinearMap.ext fun f ↦ TauCeti.Comodule.Hom.ext fun z ↦ h (f z)
  have he : A.range.map T.toLinearMap = B.range := by
    rw [← LinearMap.range_comp, hComm]
    exact LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr R.surjective)
  exact (T.ofSubmodules A.range B.range he).finrank_eq.symm

theorem multiplicity_of_equiv {A X Y W : Type} [CommRing A] [Bialgebra ℂ A]
    [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ A X]
    [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ A Y]
    [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ A W]
    [FiniteDimensional ℂ W] (hred : IsLinearlyReductive.{0} A)
    (j : TauCeti.Comodule.Hom ℂ A X Y) (hj : Function.Bijective j) :
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A W Y) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A W X) :=
  (LinearEquiv.ofBijective (RationalComodule.postcompose (U := W) j)
    ⟨RationalComodule.postcompose_injective j hj.1,
      RationalComodule.postcompose_surjective hred j hj.2⟩).finrank_eq.symm

end ClassicalFPP.SectionFive.QuaternionicRay
