import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicCutWeights
import AlgebraicFPP.Symplectic.LeviProductOccurrence
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness

/-! Descent of the compact lowest-type condition to the zero axes. -/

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

namespace LowerAxes
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  [Q.ambientPair.Presentation] (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A) l} [P₂.Presentation] {Γ : PairConjugation P₂}
  {M : Representations.{0} Q.leviPair}
  {J : Representations.{0} (originalQuaternionicSymplecticCartanPair r t).pairCoordinates}
  {W : Representations.{0} P₂}
  {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {α : Weight p} {β : Weight q} {γ : Weight r} {η : Weight t}
local notation "ω" => originalQuaternionicRowWeight p q α β
local notation "ω₁" => originalQuaternionicRowWeight r t γ η

private theorem replace_entry {a b c d : ℂ} (s t : ℂ)
    (ha : a = b) (hc : c = d) (h : a + s = b + t) : c + s = d + t :=
  congrArg₂ (· + ·) hc (add_left_cancel ((congrArg (· + s) ha.symm).trans h))

/-- Let a compact Levi type be lowest in the product. Fixing its
second factor, every change of the first factor changes the squared
shifted norm by precisely the corresponding amount on the smaller
symplectic pair. Hence its restriction is lowest there. -/
theorem lowest
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      (quaternionicRealStructure r t) Γ M J W)
    (real : CompactRealization Γ)
    (weights : ProductWeights (A := A) C e L.coordinates)
    (he : Function.Injective e)
    (axes : ∀ i, let a := originalQuaternionicCompactCartanCoordinates p q C.compactGrading
      Sum.elim a.1 a.2 i = 0 ↔ i ∈ Set.range e)
    (base : Restricts e (ω) (ω₁)) (hs : siteAt γ η = siteAt α β ∘ e)
    {θ : LeviCompactType B} {ξ : W[p,q]}
    (low : C.IsLeviLowest M θ ξ) (hw : (ω) = @Add.add (W[p,q]) inferInstance ξ C.noncompactShift)
    {δ : CompactType K[r,t]} (hδ : (D[r,t]).IsHighestWeight δ (ω₁)) :
    (D[r,t]).IsLowest J.coaction δ := by
  have hr : Restricts e ξ (ω₁) := by
    intro i
    have hz := quaternionic_noncompactShift_coordinate_zero C (e i) ((axes _).mpr ⟨i,rfl⟩)
    have h := (LinearMap.congr_fun hw.symm (B[p,q] (e i))).trans (base i)
    exact ((congrArg (ξ (B[p,q] (e i)) + ·) hz).trans (add_zero _)).symm.trans h
  let shift : W[p,q] := (2 : ℕ) • C.leviRhoCompact
  have hr' : Restricts e (ξ + shift) ((ω₁) + 2 • (D[r,t]).rho) :=
    shifted_restrict C hw axes hs
  obtain ⟨σ,hσ⟩ := weights θ ξ low.2.1
  have pts := quaternionicCompactRealization r t
  have exists_type (τ : CompactType K[r,t]) :
      ∃ U, IsRationalProductCompactType τ σ U := by
    obtain ⟨ε₁,s₁,_,_⟩ := pts
    obtain ⟨ε₂,s₂,_,_⟩ := real
    exact exists_rationalProductCompactType ε₁ ε₂ s₁ s₂ τ σ
  obtain ⟨U,hU⟩ := exists_type δ
  have hu := hσ δ (ω₁) hδ ξ hr (by rw [sub_self]; exact fun _ _ ↦ rfl) U hU
  obtain ⟨hδo,hσo⟩ := (L.occurs_product_iff pts real hU).mp
    (C.leviType_occurs_of_same_highestWeight M _ θ ξ hu low.2.1 low.1)
  refine ⟨hδo,(ω₁),hδ,?_⟩
  intro τ ν ho hν
  obtain ⟨ζ,hζ,hout⟩ := replace_weight he ξ ν
  obtain ⟨V,hV⟩ := exists_type τ
  have hle := low.2.2 _ ζ ((L.occurs_product_iff pts real hV).mpr ⟨ho,hσo⟩)
    (hσ τ ν hν ζ hζ hout V hV)
  have hrν : Restricts e (ζ + shift) (ν + 2 • (D[r,t]).rho) :=
    fun i ↦ replace_entry (shift (B[p,q] (e i))) (((2 : ℕ) • (D[r,t]).rho) (B[r,t] i))
      (hr i) (hζ i) (hr' i)
  have hs' : Supported e ((ζ + shift) - (ξ + shift)) :=
    (congrArg (Supported e) (add_sub_add_right_eq_sub ζ ξ shift)).mpr hout
  have hsq := square_difference he hr' hrν hs'
  exact sub_nonneg.mp (le_trans (sub_nonneg.mpr hle) (le_of_eq hsq.symm))

end LowerAxes
end ClassicalFPP.SectionFive
