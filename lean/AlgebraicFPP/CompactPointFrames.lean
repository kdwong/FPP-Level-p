import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPointWeights
import ClassicalFPP.CompactExteriorHighestFrame

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open RationalComodule Representations

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

/-- The determinant of a Borel-stable subspace is a highest vector. A point
acting trivially on the ambient space still acts trivially on its exterior power. -/
theorem PointWeight.of_frame {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (p : (B) →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ (B) V)
    (hp : atPoint p c = LinearMap.id) (μ : Λ)
    (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    (d : D.h → Module.End ℂ W) (n : 𝔫 → Module.End ℂ W)
    (hd : ∀ t v, f (d t v) = P.compactRationalAction c t.val (f v))
    (hn : ∀ t v, f (n t v) = P.compactRationalAction c t.val (f v))
    (ht : ∀ t, LinearMap.trace ℂ W (d t) = μ t)
    (hz : ∀ t, LinearMap.trace ℂ W (n t) = 0) :
    D.PointWeight hA p μ 1 := by
  let T := P.compactRationalModule hA c
  let S : Submodule ℂ T.V := LinearMap.range f
  let e : W ≃ₗ[ℂ] S := LinearEquiv.ofInjective f hf
  letI : FiniteDimensional ℂ S := Module.Finite.equiv e
  have hs (L : Module.End ℂ W) (X : P.k)
      (h : ∀ v, f (L v) = P.compactRationalAction c X (f v)) (s : S) :
      S.subtype (e.conj L s) = T.action X (S.subtype s) := by
    obtain ⟨v,rfl⟩ := e.surjective s
    change f (L (e.symm (e v))) = P.compactRationalAction c X (f v)
    rw [e.symm_apply_apply]
    exact h v
  obtain ⟨v,hv,hc,hu⟩ := exists_highestFrame_exteriorPower hA T D.h (𝔫) μ S
    (fun t ↦ e.conj (d t)) (fun t ↦ e.conj (n t))
    (fun t ↦ hs _ _ (hd t)) (fun t ↦ hs _ _ (hn t))
    (fun t ↦ (LinearMap.trace_conj' (d t) e).trans (ht t))
    (fun t ↦ (LinearMap.trace_conj' (n t) e).trans (hz t))
  let r := Module.finrank ℂ S
  refine ⟨T.exteriorPowerModule hA r,inferInstanceAs (FiniteDimensional ℂ (⋀[ℂ]^r V)),
    ?_,v,hv,hc,hu⟩
  intro x
  rw [exteriorPowerModule_coaction,exteriorPower_atPoint]
  have he : atPoint p T.coaction = LinearMap.id := by
    rw [show T.coaction = c from P.compactRationalModule_coaction hA c]
    exact hp
  rw [he,exteriorPower.map_id,LinearMap.id_apply,one_smul]

end ClassicalFPP.CompactWeightData
