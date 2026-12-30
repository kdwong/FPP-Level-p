import SharedGK.Modules.Basic
import AlgebraicFPP.SimpleCoefficient
import ClassicalFPP.CompactHighestVectorType
import ClassicalFPP.RationalPoints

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

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

/-- The simple compact quotients of a finite joint module distinguish
vectors. The quotient can be taken on the original space. -/
theorem detect_by_compact_type (T : Representations.{0} (K₀)) [FiniteDimensional ℂ T.V]
    (v : T.V) (hv : v ≠ 0) :
    ∃ δ : CompactType A,
      letI := T.coaction
      letI := δ.action
      ∃ f : Hom ℂ (B) T.V (Fin δ.dim → ℂ), f v ≠ 0 := by
  obtain ⟨Y,S,i,q,hY,hi,hq,w,hw,h₀⟩ :=
    T.exists_irreducible_subquotient_preserving_vector hA v hv
  letI : FiniteDimensional ℂ S.V := FiniteDimensional.of_injective (linearMap i) hi
  letI : FiniteDimensional ℂ Y.V := FiniteDimensional.of_surjective (linearMap q) hq
  letI := Y.coaction
  have hs : Nontrivial Y.V ∧ ∀ U : TauCeti.Subcomodule ℂ (B) Y.V, U = ⊥ ∨ U = ⊤ := by
    refine ⟨hY.1,fun U ↦ hY.2 U ?_⟩
    intro x z hz
    obtain ⟨t,rfl⟩ := P.compactLiePair_full hA x
    letI := U.instComodule
    let u : U := ⟨z,hz⟩
    have he := (LinearMap.congr_fun (Y.differential t) z).trans
      (differential_natural t U.subtype u)
    rw [he]
    exact (coactComponent (tangentFunctional (B) t) u).property
  obtain ⟨δ,e,he⟩ := exists_compactType_equiv_of_simple Y.coaction hs
  letI := δ.action
  letI := S.coaction
  letI := T.coaction
  let a : Hom ℂ (B) (Fin δ.dim → ℂ) Y.V := ⟨e.toLinearMap,he⟩
  obtain ⟨r,hr⟩ := compact_retraction T S.coaction (toComoduleHom (morphism_intertwines i)) hi
  obtain ⟨b,hb⟩ := compact_retraction Y δ.action a e.injective
  let f := (toComoduleHom (morphism_intertwines q)).comp r
  refine ⟨δ,b.comp f,?_⟩
  have heq : f v = linearMap q w := by
    rw [← hw]
    exact congrArg (linearMap q) (hr w)
  have h₁ : b (f v) = e.symm (f v) := by
    simpa only [show a (e.symm (f v)) = f v from e.apply_symm_apply _] using hb (e.symm (f v))
  intro h
  apply h₀
  have hz := h₁.symm.trans h
  exact heq.symm.trans (e.symm.injective (hz.trans e.symm.map_zero.symm))

end ClassicalFPP.CompactWeightData
