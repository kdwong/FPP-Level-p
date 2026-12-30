import AlgebraicFPP.Symplectic.QuaternionicExchangeHighest
import AlgebraicFPP.Symplectic.QuaternionicCutWeights
import ClassicalFPP.CompactLowestTypeCost

/-! Preservation of the minimum of the shifted compact norm for exchanged rows. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t
local notation "W[" r "," t "]" => Module.Dual ℂ (originalQuaternionicCompactCartan r t)
open WithConv ClassicalFPP.RationalComodule
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance

variable {p q r t : ℕ}

open ClassicalFPP.SectionTen

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G[" r "," t "]" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))
local notation "A[" r "," t "]" => ℂ ⊗[ℝ] K[r,t]
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool}

namespace AxisIsomorphism

variable (d : AxisIsomorphism e) (he : RowAxes b e) (hs : Function.Surjective e)
local notation "bij" => (show Function.Bijective e from ⟨he.injective,hs⟩)
local notation "φ" => d.coordinate.toBialgHom.toCoalgHom
local notation "changeType" => corestrictCompactType (φ) d.coordinate.injective

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
  (hL : AlgebraicPointsSeparate (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra r t))

private theorem replace_entry {a b c d : ℂ} (s t : ℂ)
    (ha : a = b) (hc : c = d) (h : a + s = b + t) : c + s = d + t :=
  congrArg₂ (· + ·) hc (add_left_cancel ((congrArg (· + s) ha.symm).trans h))

include C he hs in
theorem lowest (Y : Representations.{0} (P[p,q]).pairCoordinates)
    {θ : CompactType K[p,q]} {δ : CompactType K[r,t]} {μ : W[p,q]} {ν : W[r,t]}
    (hlow : (D[p,q]).IsLowest Y.coaction θ) (hθ : (D[p,q]).IsHighestWeight θ μ)
    (hδ : (D[r,t]).IsHighestWeight δ ν)
    (ho : δ.Occurs (d.full.pull hL Y).coaction)
    (hr : Restricts e μ ν)
    (hr' : Restricts e (μ + 2 • (D[p,q]).rho) (ν + 2 • (D[r,t]).rho)) :
    (D[r,t]).IsLowest (d.full.pull hL Y).coaction δ := by
  refine ⟨ho,ν,hδ,?_⟩
  intro τ η hτ hη
  obtain ⟨σ,rfl⟩ := Identifies.exists_type d.coordinate τ
  have hσ : σ.Occurs Y.coaction := by
    apply (compactType_occurs_corestrict_iff (φ) d.coordinate.injective σ Y.coaction).mp
    unfold Identifies.pull at hτ
    rw [pairCoordinateTransport_coaction] at hτ
    exact hτ
  obtain ⟨ξ,hξ,_⟩ := LowerAxes.replace_weight he.injective μ η
  have hle := C.compactType_cost_le_of_isLowest hlow hθ hσ ((d.highest he hs σ hξ).mp hη)
  have hs' : Restricts e (ξ + 2 • (D[p,q]).rho) (η + 2 • (D[r,t]).rho) :=
    fun i ↦ replace_entry (((2 : ℕ) • (D[p,q]).rho) (B[p,q] (e i)))
      (((2 : ℕ) • (D[r,t]).rho) (B[r,t] i)) (hr i) (hξ i) (hr' i)
  have hsq := LowerAxes.square_difference he.injective hr' hs'
    (fun i h ↦ (h (hs i)).elim)
  exact sub_nonneg.mp (le_trans (sub_nonneg.mpr hle) (le_of_eq hsq.symm))

end AxisIsomorphism
end ClassicalFPP.SectionFive
