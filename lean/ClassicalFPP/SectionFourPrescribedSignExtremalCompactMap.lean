import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourCentralOrdinaryIsotropicIntertwiner
import ClassicalFPP.OrdinaryDiscretePlaneTensorReindex
import ClassicalFPP.SectionFourLemma44Statement

/-! The compact map for the actual tensor specified in Lemma 4.4. -/

noncomputable section
open Langlands.HarishChandra

open Module LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform
local notation "F" => fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q}
local notation "coordinates" => centralLinearLeviCoordinates s hs hpos μ hμ hlen hform
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "V" => Fin n → ℂ
local notation "E" => (⋀[ℂ]^(s + b) V) ⊗[ℂ] (⋀[ℂ]^s V)

/-- For the inducing datum specified by Lemma 4.4, its compact
representation admits a nonzero map into the irreducible summand
containing the highest tensor of exterior degrees `s + b` and `s`. -/
theorem centralPlaneInducingDatum_exists_extremalCompactMap
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (Y : HC.{0} (splitSymplecticPresentation n).pair)
    (hdatum : CentralPlaneInducingDatum hs hpos μ hμ hlen hform Y)
    (c : TauCeti.Comodule ℂ A X) (h : s + b ≤ n) (f : X →ₗ[ℂ] E) (hf : Function.Injective f)
    (hcol : f.rTensor A ∘ₗ c.coact =
      (centralNativeExteriorTensorDetInverse n (s + b) s).coact ∘ₗ f)
    (hv : centralExteriorHighestVector h ⊗ₜ[ℂ]
      centralExteriorHighestVector ((Nat.le_add_right s b).trans h) ∈ f.range) :
    ∃ J : OrdinaryInduction.SRV.InductionGeometry (G) O T,
      (I).SameCompactRestrictions J ∧
      ∃ (Z : Representations.{0} J.leviPair) (S : Finset Line) (ν : Module.Dual ℂ (G).splitSpace),
        S.card = j ∧ J.IsDominant ν ∧
        (∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
          H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) ∧
        Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
          (OrdinaryInduction.LinearLeviCoordinates.plane (F) (P) (coordinates))
          (coordinates).compact (centralOrdinarySubsetSign s hs S)) ∧
        OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) Y) (J.data.ordinaryFrom Z ν) ∧
        ∃ M : Z.V →ₗ[ℂ] X, M ≠ 0 ∧ M.rTensor O ∘ₗ Z.coact =
          (ClassicalFPP.corestrictRationalComodule
            (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom c).coact ∘ₗ M := by
  obtain ⟨J, hJ, Z, S, ν, hS, hν, hreal, ⟨Z₀⟩, hquo⟩ := hdatum
  let e := centralLinearLeviPlaneEquiv s hs hpos hlen
  let γ (i : Fin s) := centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt
  have hγ : (coordinates).compact ∘ e = γ := rfl
  have hL : Fintype.card (Sᶜ : Finset Line) = b := by
    have hh : Fintype.card Line = j + b :=
      (Fintype.card_congr (centralOrdinaryLineEquiv s hs hlen)).symm.trans (Fintype.card_fin (j + b))
    rw [Fintype.card_coe, Finset.card_compl, hh, hS]
    omega
  let L : Fin b ≃ (Sᶜ : Finset Line) := Fintype.equivOfCardEq ((Fintype.card_fin b).trans hL.symm)
  have Z₁ := Z₀.reindex e
  rw [hγ, ← compl_compl S] at Z₁
  obtain ⟨M, hM, hcolM, _⟩ :=
    centralOrdinaryIsotropicExterior_extremalIntertwiner s hs Sᶜ L Z₁ c h f hf hcol hv
  exact ⟨J, hJ, Z, S, ν, hS, hν, hreal, ⟨Z₀⟩, hquo, M, hM, hcolM⟩

end ClassicalFPP.SectionFour
