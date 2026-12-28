import ClassicalFPP.BernsteinTensorReciprocity
import ClassicalFPP.OrdinaryCompletedTensor

noncomputable section
open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local instance ordinaryBernsteinReciprocityFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Res" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F₀" => tensorRight (restrictCompact r T) hB
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (restrictCompact r T)) hB
local notation "b" => tensorDualAdjunction hC T
local notation "c" => tensorDualAdjunction hB (restrictCompact r T)
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
local notation "η" => ordinaryRestrictionToCompleted D hD hDfin S hS hSfin r hP hQ
local notation "E" => bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ
local notation "Ec" => bernsteinCompletedHomEquiv D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- On common-identity targets, ordinary Bernstein reciprocity commutes with tensor transposition. -/
theorem bernsteinHomEquivOfCommonUnit_tensor
    (X : Representations.{u} Q) (Y : Representations.{u} P)
    (hY : HasCommonCompactUnit D hD hDfin hP Y)
    (hGY : HasCommonCompactUnit D hD hDfin hP ((G).obj Y))
    (f : (Ind).obj ((F₀).obj X) ⟶ Y) :
    E ((G).obj Y) hGY X ((b).homEquiv ((Ind).obj X) Y ((p).hom.app X ≫ f)) ≫
        (restrictCompactTensorDualIso r hC hB T).hom.app Y =
      (c).homEquiv X (restrictCompact r Y) (E Y hY ((F₀).obj X) f) := by
  let a := bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
  let ft := (b).homEquiv ((Ind).obj X) Y ((p).hom.app X ≫ f)
  let e := completedRestrictionTensorDualNatIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
  have ha (U : Representations.{u} Q) (V : Representations.{u} P) (k : (Ind).obj U ⟶ V) :
      a.homEquiv U V k = Ec U V k := by
    simp only [a, bernsteinCompletedAdjunction, Adjunction.adjunctionOfEquivRight,
      Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  have hm : Ec X ((G).obj Y) ft ≫ e.hom.app Y =
      (c).homEquiv X ((Res).obj Y) (Ec ((F₀).obj X) Y f) := by
    have h := bernsteinTensorProjection_reciprocity
      D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T X Y f
    change a.homEquiv X ((G).obj Y) ft ≫ e.hom.app Y =
      (c).homEquiv X ((Res).obj Y) (a.homEquiv ((F₀).obj X) Y f) at h
    rw [ha, ha] at h
    exact h
  have hreg := ordinaryRestrictionToCompleted_tensor
    D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T Y
  have h₁ := bernsteinHomEquivOfCommonUnit_comp_regular
    D hD hDfin S hS hSfin r hP hQ ((G).obj Y) hGY X ft
  have h₂ := bernsteinHomEquivOfCommonUnit_comp_regular
    D hD hDfin S hS hSfin r hP hQ Y hY ((F₀).obj X) f
  let iy := ordinaryCompletedRestrictionIso D hD hDfin S hS hSfin r hP hQ Y hY
  have : Mono ((G₀).map (η Y)) := inferInstanceAs (Mono ((G₀).mapIso iy).hom)
  apply (cancel_mono ((G₀).map (η Y))).mp
  calc
    _ = E ((G).obj Y) hGY X ft ≫ (η ((G).obj Y) ≫ e.hom.app Y) := by
      rw [Category.assoc, ← hreg]
      rfl
    _ = Ec X ((G).obj Y) ft ≫ e.hom.app Y := by rw [← Category.assoc, h₁]
    _ = (c).homEquiv X ((Res).obj Y) (Ec ((F₀).obj X) Y f) := hm
    _ = (c).homEquiv X (restrictCompact r Y) (E Y hY ((F₀).obj X) f) ≫
        (G₀).map (η Y) := by
      rw [← h₂]
      exact (c).homEquiv_naturality_right _ (η Y)

end ClassicalFPP.PairHecke
