import AlgebraicFPP.Symplectic.QuaternionicRayProjection
import AlgebraicFPP.Symplectic.QuaternionicRayCentralizer

/-! Equality of the Levi algebras and identification of their compact groups. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive.QuaternionicRay

attribute [local instance 100] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "A₀" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "H" d:arg => ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)
local notation "w" => quaternionicOrdinaryCanonicalSplitEigenvalues s m

local notation "R" d:arg => quaternionicLieCentralizerRestriction (s + m) s (H d)
local notation "K" d:arg => quaternionicLieCentralizerCoordinateAlgebra (s + m) s (H d)
local notation "L" d:arg => quaternionicResidualOrdinaryLevi s m d
local notation "Q" d:arg => quaternionicResidualOrdinaryLeviPair s m d

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

theorem compact_comparison (c d : Fin s → ℝ)
    (hblock : ∀ i j : A₀ ⊕ A₀, w c i = w c j ↔ w d i = w d j) :
    ∃ e : (K c) ≅ (K d), (R c) ≫ e.hom = (R d) := by
  have h : quaternionicLieCentralizerHopfIdeal (s + m) s (H c) =
      quaternionicLieCentralizerHopfIdeal (s + m) s (H d) :=
    le_antisymm
      (centralizerIdealLe s m _ _ (fun i j h ↦ (hblock i j).mpr h))
      (centralizerIdealLe s m _ _ (fun i j h ↦ (hblock i j).mp h))
  let A := CommHopfAlgCat.of ℂ
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
  let e : (K c) ≅ (K d) :=
    { hom := CommHopfAlgCat.quotientMapOfLe A h.le
      inv := CommHopfAlgCat.quotientMapOfLe A h.ge
      hom_inv_id := (CommHopfAlgCat.quotientMapOfLe_comp A h.le h.ge).trans
        (CommHopfAlgCat.quotientMapOfLe_refl A _)
      inv_hom_id := (CommHopfAlgCat.quotientMapOfLe_comp A h.ge h.le).trans
        (CommHopfAlgCat.quotientMapOfLe_refl A _) }
  exact ⟨e, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe A h.le⟩

theorem levi_eq (c d : Fin s → ℝ)
    (hblock : ∀ i j : A₀ ⊕ A₀, w c i = w c j ↔ w d i = w d j) :
    (L c) = (L d) :=
  le_antisymm
    (leviTransfer s m c d (fun i j h ↦ (hblock i j).mp h))
    (leviTransfer s m d c (fun i j h ↦ (hblock i j).mpr h))


end ClassicalFPP.SectionFive.QuaternionicRay
