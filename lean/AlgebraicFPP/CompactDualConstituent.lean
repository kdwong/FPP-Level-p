import AlgebraicFPP.CartanTwistGroups
import AlgebraicFPP.CompactDualPairing
import AlgebraicFPP.CompactDualSubquotient
import ClassicalFPP.CompactMultiplicityOneSubquotients

/-! The Hermitian criterion for a constituent singled out by one compact type. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{0} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

variable (hr : P.AdjointDefinedOverReal)

open ClassicalFPP.SectionSeven
local notation "𝒞" => Representations.{0} P.pairCoordinates

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem move_simple_subquotient {U S T : 𝒞}
    (i : T ≅ S) (hu : Representations.IsSubquotient U T) :
    Representations.IsSubquotient U S := by
  obtain ⟨N, k, p, hk, hp⟩ := hu
  refine ⟨N, k ≫ i.hom, p, ?_, hp⟩
  rw [linearMap_comp]
  exact (injective_of_mono i.hom).comp hk

/-- Suppose that two standard modules are dual for the compact real
form. A simple common constituent containing a compact type of
multiplicity one in the first module admits a pairing for that real form. -/
theorem compactRealFormPairing_of_opposite_modules
    (K : CompactRealization A₀) (h : CartanEquivariant P)
    (S T : 𝒞) (δ : CompactType A₀) (hs : Simple X)
    (e : compactRealFormDual hr h T ≅ S)
    (hs₁ : Representations.IsSubquotient (V) S)
    (hs₂ : Representations.IsSubquotient (V) T)
    (ho : δ.Occurs (V).coaction)
    (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1) :
    HasCompactRealFormPairing (P := P) X := by
  let W := compactRealFormDual hr h (V)
  have hx := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hw : W.IsIrreducible := twisted_irreducible h _ (cartan_dual_irreducible X hr hs)
  have hwS : Representations.IsSubquotient W S :=
    move_simple_subquotient e (compactRealFormDual_subquotient hr h hs₂)
  have hwδ : δ.Occurs W.coaction := compactType_occurs_in_compactDual hr h K (V) δ ho
  obtain ⟨i⟩ := nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates R.linearReductivity hx hw hs₁ hwS δ.action δ.simple.2 ho hwδ hm
  exact compactRealFormPairing_of_compactDualIso X hr hs h i

/-- The Hermitian criterion follows for the selected constituent of the
two modules. Only their joint actions, mutual duality and the specified
multiplicity are used. -/
theorem CompactRealization.hermitian_iff_of_opposite_modules
    (K : CompactRealization A₀) (h : CartanEquivariant P)
    (S T : 𝒞) (δ : CompactType A₀) (hs : Simple X)
    (e : compactRealFormDual hr h T ≅ S)
    (hs₁ : Representations.IsSubquotient (V) S)
    (hs₂ : Representations.IsSubquotient (V) T)
    (ho : δ.Occurs (V).coaction)
    (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1) :
    IsIsomorphicToCartanTwist (P := P) R X ↔ IsHermitian (P := P) R X :=
  cartanTwist_iff_hermitian_of_pairing X hr K.real_separating hs
    (compactRealFormPairing_of_opposite_modules X hr K h S T δ hs e hs₁ hs₂ ho hm)

end ClassicalFPP.ABPTV

#print axioms ClassicalFPP.ABPTV.compactRealFormPairing_of_opposite_modules
#print axioms ClassicalFPP.ABPTV.CompactRealization.hermitian_iff_of_opposite_modules
