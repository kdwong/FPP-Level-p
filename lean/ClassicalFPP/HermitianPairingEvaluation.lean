import ClassicalFPP.PairHermitianFunctorEvaluation
import ClassicalFPP.CompactLieHermitianConjugation

noncomputable section

open CategoryTheory Opposite
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g)
  {P : GKCoordinates C g} [P.Presentation] {K : GKCoordinates C H} [K.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
  (ip : H.incl.comp K.inclusion = P.inclusion)
  (hp : (H.incl.toLinearMap.rTensor C).comp K.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hC : AlgebraicPointsSeparate C) (γP : PairConjugation P)
  (χ : H ≃ₛₗ[starRingEnd ℂ] H)
  (hχ : ∀ x, H.incl (χ x) = γP.lie (H.incl x))

local notation "γK" => γP.restrictLie H.incl Subtype.val_injective ip hp χ hχ
local notation "ResK" => restrictLieFunctor (P := P) (Q := K) H.incl ip hp
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HK" => restrictedHermitianDualFunctor (γK) hC hK
local notation "eP" => restrictedHermitianDual_restrictLieNatIso γP H.incl
  Subtype.val_injective ip hp χ hχ hC hP hK

set_option maxHeartbeats 320000 in
/-- Evaluation of the pullback of a pairing under restriction of the Lie
action. The compact group and hence the rational dual are unchanged. -/
theorem restrictedHermitianFunctorEvaluation_pullback
    {V : Representations.{u} P} {W : Representations.{u} K}
    (m : W ⟶ (ResK).obj V)
    (b : V ⟶ (HP).obj (op V)) (b₀ : W ⟶ (HK).obj (op W))
    (hb : b₀ = m ≫ (ResK).map b ≫ (eP).hom.app (op V) ≫ (HK).map m.op)
    (v w : W.V) :
    restrictedHermitianFunctorEvaluation W (γK) hC hK (linearMap b₀ v) w =
      restrictedHermitianFunctorEvaluation V γP hC hP
        (linearMap b (linearMap m v)) (linearMap m w) := by
  subst b₀
  let t := linearMap b (linearMap m v)
  let e := (eP).hom.app (op V)
  exact (restrictedHermitianFunctorEvaluation_naturality (γK) hC hK m (linearMap e t) w).trans
    (restrictedHermitianDual_restrictLieNatIso_evaluation γP H.incl
      Subtype.val_injective ip hp χ hχ hC hP hK V t (linearMap m w))

/-- Positivity of a pullback implies positivity on the image, for either sign. -/
theorem positive_on_image_of_pairing_pullback {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (m : U →ₗ[ℂ] V) (b : V → V → ℂ) (a : U → U → ℂ)
    (h : ∀ v w, a v w = b (m v) (m w)) (s : ℂ)
    (ha : ∀ v, v ≠ 0 → 0 < (s • a v v).re) :
    ∀ y ∈ LinearMap.range m, y ≠ 0 → 0 < (s • b y y).re := by
  rintro _ ⟨v, rfl⟩ hne
  rw [← h]
  exact ha v (fun hv ↦ hne ((congrArg m hv).trans (map_zero m)))

end ClassicalFPP.Representations
