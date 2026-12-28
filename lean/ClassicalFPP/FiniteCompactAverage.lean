import ClassicalFPP.CompactTraceAveraging
import ClassicalFPP.CompactMultiplicityCoinvariants
import ClassicalFPP.FiniteIsotypicSchur

noncomputable section

open CategoryTheory TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- Every endomorphism of a finite-dimensional irreducible algebraic pair
module is scalar. -/
theorem finite_endomorphism_scalar (hT : T.IsIrreducible) (f : T ⟶ T) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  letI := hT.1
  letI := T.coaction
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (linearMap f : Module.End ℂ T.V)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  let k := f - a • 𝟙 T
  let R := stableKernel (morphism_intertwines k)
  have hRv : v ∈ R.carrier := by
    change linearMap f v - a • v = 0
    exact sub_eq_zero.mpr hv.apply_eq_smul
  rcases hT.2 R.carrier R.stable with hR | hR
  · have hz : v = 0 := by simpa only [hR, TauCeti.Subcomodule.mem_bot] using hRv
    exact False.elim (hv.2 hz)
  · refine ⟨a, LinearMap.ext fun w ↦ ?_⟩
    have hw : w ∈ R.carrier := hR ▸ TauCeti.Subcomodule.mem_top w
    exact sub_eq_zero.mp hw

variable {ι : Type u} [DecidableEq ι]
  (hC : AlgebraicPointsSeparate C) (hfull : Function.Surjective P.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

local notation "TD" => finiteDualModule hC T
local notation "TT" => tensorProduct T (TD) hC

/-- On an irreducible finite compact type, the ORIGINAL normalized tensor
average gives the scalar endomorphism determined by contraction and dimension. -/
theorem compactCoinvariantHomEquiv_self_mkQ (hT : T.IsIrreducible) (w : (TT).V) :
    linearMap (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T T
      ((coinvariantRelations (TT)).mkQ w)) =
      (contractRight ℂ T.V w / (Module.finrank ℂ T.V : ℂ)) • LinearMap.id := by
  letI := hT.1
  letI := (TT).coaction
  let f := compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T T
    ((coinvariantRelations (TT)).mkQ w)
  obtain ⟨a, ha⟩ := finite_endomorphism_scalar T hT f
  have ht : LinearMap.trace ℂ T.V (linearMap f) = contractRight ℂ T.V w := by
    rw [compactCoinvariantHomEquiv_mkQ, tensorProduct_coaction]
    have hd : (TD).coaction = finiteDual T.coaction hC :=
      (inferInstance : P.Presentation).action_injective (action_coaction (TD))
    erw [hd]
    exact trace_dualTensorHom_averageAtTrivial T.coaction hC D hD i₀ h₀ w
  have hdim : (Module.finrank ℂ T.V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos)
  have hs : a * (Module.finrank ℂ T.V : ℂ) = contractRight ℂ T.V w := by
    simpa only [ha, map_smul, LinearMap.trace_id, smul_eq_mul] using ht
  exact ha.trans (congrArg (fun z : ℂ ↦ z • (LinearMap.id : T.V →ₗ[ℂ] T.V))
    ((eq_div_iff hdim).2 hs))

end ClassicalFPP.Representations
