import ClassicalFPP.PairExteriorPower
import ClassicalFPP.CompactFiniteHom
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open CategoryTheory LieAlgebra ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (hA : AlgebraicPointsSeparate A)
  (T : Representations.{u} P)
  (h n : LieSubalgebra ℂ g) (μ : Module.Dual ℂ h)
  (S : Submodule ℂ T.V) [FiniteDimensional ℂ S]
  (D : h → Module.End ℂ S) (N : n → Module.End ℂ S)
  (hD : ∀ t s, S.subtype (D t s) = T.action (t : g) (S.subtype s))
  (hN : ∀ t s, S.subtype (N t s) = T.action (t : g) (S.subtype s))
  (htrace : ∀ t, LinearMap.trace ℂ S (D t) = μ t)
  (htrace₀ : ∀ t, LinearMap.trace ℂ S (N t) = 0)

include hD hN htrace htrace₀ in
/-- A subspace stable under the Cartan and positive root operators gives a
highest vector in the actual rational exterior power. Its weight is the
trace of the Cartan action on the subspace. -/
theorem exists_highestFrame_exteriorPower :
    let L := T.exteriorPowerModule hA (Module.finrank ℂ S)
    ∃ v : L.V, v ≠ 0 ∧ (∀ t : h, L.action (t : g) v = μ t • v) ∧
      ∀ t : n, L.action (t : g) v = 0 := by
  intro L
  let d := Module.finrank ℂ S
  have hdim : Module.finrank ℂ (⋀[ℂ]^d S) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  letI : Nontrivial (⋀[ℂ]^d S) := Module.nontrivial_of_finrank_pos (R := ℂ) (hdim ▸ Nat.one_pos)
  obtain ⟨z, hz⟩ := exists_ne (0 : ⋀[ℂ]^d S)
  let j := exteriorPower.map d S.subtype
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hj : Function.Injective j := by
    have hp' : p.comp S.subtype = LinearMap.id := hp
    have he : (exteriorPower.map d p).comp j = LinearMap.id := by
      change (exteriorPower.map d p).comp (exteriorPower.map d S.subtype) = LinearMap.id
      rw [← exteriorPower.map_comp, hp', exteriorPower.map_id]
    exact (show Function.LeftInverse (exteriorPower.map d p) j from LinearMap.congr_fun he).injective
  refine ⟨j z, fun hzero ↦ hz (hj (hzero.trans j.map_zero.symm)), ?_, ?_⟩
  · intro t
    change exteriorAction (T.action (t : g)) d (j z) = μ t • j z
    rw [← exteriorAction_natural _ _ _ (hD t), topExteriorAction_eq_trace, htrace, map_smul]
  · intro t
    change exteriorAction (T.action (t : g)) d (j z) = 0
    rw [← exteriorAction_natural _ _ _ (hN t), topExteriorAction_eq_trace,
      htrace₀, zero_smul, map_zero]

end ClassicalFPP.Representations
