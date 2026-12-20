import ClassicalFPP.RationalExteriorCharacters
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The character basis of an exterior power of a diagonal comodule. -/

noncomputable section
open scoped TensorProduct BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace ClassicalFPP.RationalComodule

/-- The exterior basis indexed by k-element subsets has the product
character on those same subsets. -/
theorem exteriorPowerComodule_basis_of_characters
    {B W I : Type*} [CommRing B] [Bialgebra ℂ B]
    [AddCommGroup W] [Module ℂ W] [Fintype I] [LinearOrder I]
    (d : TauCeti.Comodule ℂ B W) (b : Module.Basis I ℂ W) (c : I → B)
    (hb : ∀ i, d.coact (b i) = b i ⊗ₜ[ℂ] c i)
    (k : ℕ) (S : Set.powersetCard I k) :
    (exteriorPowerComodule d k).coact (b.exteriorPower k S) =
      b.exteriorPower k S ⊗ₜ[ℂ] ∏ i ∈ S.val, c i := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  let f := Set.powersetCard.ofFinEmbEquiv.symm S
  have he := exteriorPowerComodule_ιMulti_of_character d k
    (fun a ↦ b (f a)) (fun a ↦ c (f a)) (fun a ↦ hb (f a))
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, Set.powersetCard.ofFinEmbEquiv_apply,
      Set.powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.prod_map]
  exact he

end ClassicalFPP.RationalComodule
