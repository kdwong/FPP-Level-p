import ClassicalFPP.CoinvariantQuotient

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.CompactHecke

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  (f : Hom ℂ B V W) (e : V ≃ₗ[ℂ] W) (hf : f.toLinearMap = e.toLinearMap)

/-- A colinear linear equivalence descends canonically to rational coinvariants. -/
def coinvariantEquivOfHomEquiv :
    RationalCoinvariants (C := B) (V := V) ≃ₗ[ℂ] RationalCoinvariants (C := B) (V := W) := by
  have hs : Function.Surjective f.toLinearMap := by rw [hf]; exact e.surjective
  have hk : LinearMap.ker f.toLinearMap = ⊥ := by
    rw [hf]
    exact LinearMap.ker_eq_bot_of_injective e.injective
  exact coinvariantEquivOfSurjective f hs (hk.le.trans bot_le)

@[simp] theorem coinvariantEquivOfHomEquiv_mkQ (v : V) :
    coinvariantEquivOfHomEquiv f e hf ((coinvariantRelations B V).mkQ v) =
      (coinvariantRelations B W).mkQ (f.toLinearMap v) := rfl

end ClassicalFPP.CompactHecke
