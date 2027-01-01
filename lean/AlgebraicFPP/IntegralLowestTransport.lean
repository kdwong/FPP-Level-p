import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPositionTheorem
import ClassicalFPP.CompactTypeHighestComparison

/-! Transport of the lowest compact type among realizations of a fixed highest weight. -/
set_option Elab.async false
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 430000

namespace ClassicalFPP.CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {μ τ : CompactType A} {w : Dual ℂ D.h}

open TauCeti.Comodule in
theorem lowest_of_equal_highest (K : ABPTV.CompactRealization A)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (hD : D.HasKillingNorm) {d : RationalRepresentation A V}
    (hμ : D.IsHighestWeight μ w) (hlow : D.IsLowest d μ)
    (hτ : D.IsHighestWeight τ w) (hocc : τ.Occurs d) :
    D.IsLowest d τ := by
  letI := μ.action
  letI := τ.action
  obtain ⟨f,hf⟩ := D.same_highest_equiv K.algebraicPoints hc (D.compact_root_action hD) hμ hτ
  have nat (a : Dual ℂ (ℂ ⊗[ℝ] A)) (v : Fin μ.dim → ℂ) :
      coactComponent a (f v) = f (coactComponent a v) := by
    rw [coactComponent_apply, coactComponent_apply, ← f.map_coact_apply,
      LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  obtain ⟨_,q,⟨v,hv,ht,hp⟩,hcost⟩ := hlow
  refine ⟨hocc,q,⟨f v,fun e ↦ hv (hf.1 (e.trans (map_zero f).symm)),?_,?_⟩,hcost⟩
  · intro X
    exact (nat _ _).trans ((congrArg f (ht X)).trans (map_smul f _ _))
  intro X
  exact (nat _ _).trans ((congrArg f (hp X)).trans (map_zero f))

#print axioms lowest_of_equal_highest
end ClassicalFPP.CompactWeightData
