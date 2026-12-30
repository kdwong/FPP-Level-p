import AlgebraicFPP.TypeIntertwiner
import AlgebraicFPP.MixedSubquotients

/-! Restriction of a possibly singular invariant form to a prescribed constituent. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

open ClassicalFPP.SectionSeven

variable (X : HC.{0} R.pair)
  (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
  (K : CompactRealization A₀) (S : Representations.{0} P.pairCoordinates)

local notation "V" => inCoordinates (P := P.pairCoordinates) R X
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "kpt" => K.complexPoints

include hr h in
/-- A compact invariant form on an admissible standard module may be
singular or fail to be Hermitian. A single nonzero coefficient in the
second variable on a type of multiplicity one suffices to establish
self-duality of the prescribed irreducible constituent. -/
theorem compactRealFormPairing_of_compact_coefficient (hs : Simple X)
    (hS : S.CompactAdmissible) (hx : Representations.IsSubquotient (V) S)
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : letI := δ.action; letI := S.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) = 1)
    (b : S.V →ₗ⋆[ℂ] S.V →ₗ[ℂ] ℂ)
    (hk : ∀ k v w, b (atPoint ((kpt) k).ofConv S.coaction v)
      (atPoint ((kpt) k).ofConv S.coaction w) = b v w)
    (hl : ∀ (x : g₀) v w, b (S.action (1 ⊗ₜ[ℝ] P.theta x) v) w +
      b v (S.action (1 ⊗ₜ[ℝ] x) w) = 0)
    (hn : letI := δ.action; letI := S.coaction
      ∃ (a : TauCeti.Comodule.Hom ℂ (A) (Fin δ.dim → ℂ) S.V) (t : Fin δ.dim → ℂ)
        (v : S.V), b v (a t) ≠ 0) :
    HasCompactRealFormPairing (P := P) X := by
  obtain ⟨f, hf⟩ := exists_map_of_compact_mixed_pairing hr h K S S b hk hl
  refine compactRealFormPairing_of_standard_subquotient X hr h K S hs hS hx ?_ δ ho hm
  refine Representations.IsSubquotient.of_intertwiner_nonzero_on_type hx
    ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs)
    R.linearReductivity δ.action ho hm f ?_
  let _ := δ.action
  let _ := S.coaction
  obtain ⟨a, t, v, hv⟩ := hn
  refine ⟨a, t, fun hzero ↦ hv ?_⟩
  rw [← hf, hzero, map_zero, LinearMap.zero_apply]

end ClassicalFPP.ABPTV
