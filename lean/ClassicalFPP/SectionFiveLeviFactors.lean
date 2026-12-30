import AlgebraicFPP.Symplectic.QuaternionicRows
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFiveConclusion
import ClassicalFPP.LeviProductPositions

/-! Restriction of weights and occurrence on a symplectic direct factor. -/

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
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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
  {X : HC.{0} (quaternionicSymplecticPresentation p q).pair} {μ : CompactType K[p,q]} {ω : W[p,q]}
  {J : Representations.{0} (P[r,t]).pairCoordinates}

def Restricts (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) (η : W[p,q]) (ξ : W[r,t]) :=
  ∀ i, η (B[p,q] (e i)) = ξ (B[r,t] i)

def Supported (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) (Δ : W[p,q]) :=
  ∀ i ∉ Set.range e, Δ (B[p,q] i) = 0

/-- The compact highest-weight rule in coordinates of a direct product.
For each highest weight the second compact factor is held fixed while
the first varies. There is no occurrence or signature assertion. -/
def ProductWeights {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic (P[p,q]) B} [Q.ambientPair.Presentation] (C : BottomLayerCartan (D[p,q]) Q)
    (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) (Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A))) :=
  ∀ θ (ξ : W[p,q]), C.IsLeviHighestWeight θ ξ → ∃ σ : CompactType A,
    ∀ δ ν, (D[r,t]).IsHighestWeight δ ν → ∀ η, Restricts e η ν →
      Supported e (η - ξ) → ∀ T, IsRationalProductCompactType δ σ T →
        C.IsLeviHighestWeight (productLeviCompactType Φ T) η

/-- The direct factor of a graded Levi on its zero axes. The full-rank
case is change of coordinates by a permutation of the compact factors. -/
inductive ZeroFactor (X : HC.{0} (quaternionicSymplecticPresentation p q).pair) (μ : CompactType K[p,q]) (ω : W[p,q])
    (h23 : ABPTV.Theorem23Statement (P[p,q])) (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q)
    (J : Representations.{0} (P[r,t]).pairCoordinates) : Prop where
  | whole (onto : Function.Surjective e) (E : J.V ≃ₗ[ℂ] X.obj.V)
      (pull : ∀ H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X,
        ∃ G : J.InvariantHermitianForm (quaternionicRealStructure r t),
          ∀ x y, G.toForm x y = H.toForm (E x) (E y))
      (types : ∀ θ η, (D[p,q]).IsHighestWeight θ η → ∀ δ ξ,
        (D[r,t]).IsHighestWeight δ ξ → Restricts e η ξ →
          ∀ x, x ∈ δ.isotypic J.coaction ↔ E x ∈ θ.isotypic (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction)
  | product {B A l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
      [LieRing l] [LieAlgebra ℂ l] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A) l} [P₂.Presentation]
      {γ : PairConjugation P₂} {W : Representations.{0} P₂}
      {Q : ProperThetaStableParabolic (P[p,q]) B} [Q.ambientPair.Presentation] {C : BottomLayerCartan (D[p,q]) Q}
      (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (hω : I.weight = ω)
      (axes : ∀ i, let a := originalQuaternionicCompactCartanCoordinates p q C.compactGrading
        Sum.elim a.1 a.2 i = 0 ↔ i ∈ Set.range e)
      (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
        (quaternionicRealStructure r t) γ (I.selectedLevi h23).inducing J W)
      (real : CompactRealization γ) (irr : W.IsIrreducible)
      (weights : ProductWeights (A := A) C e L.coordinates)

variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {h23 : ABPTV.Theorem23Statement (P[p,q])}

/-- The weight comparison determines both full isotypic spaces. In
particular, occurrence of the prescribed factor type follows from
occurrence of the selected Levi type. -/
theorem ZeroFactor.positions (factor : ZeroFactor X μ ω h23 e J)
    (low : (D[p,q]).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ) (hw : (D[p,q]).IsHighestWeight μ ω)
    {δ : CompactType K[r,t]} {ξ : W[r,t]} (hδ : (D[r,t]).IsHighestWeight δ ξ)
    (base : Restricts e ω ξ) :
    δ.Occurs J.coaction ∧ ∀ (τ : CompactType K[r,t]) (ν : W[r,t]) (Δ : W[p,q]),
      (D[r,t]).IsHighestWeight τ ν → Restricts e (ω + Δ) ν → Supported e Δ →
        ResidualPosition (D[p,q]) X μ ω Δ h23 (quaternionicRealStructure r t) J δ τ := by
  cases factor with
  | whole _ E pull types =>
    have h := types μ ω hw δ ξ hδ base
    refine ⟨?_, fun τ ν Δ ht he _ ↦ .whole E pull (fun x ↦ (h x).mp)
      (fun θ hθ x ↦ (types θ _ hθ τ ν ht he x).mp)⟩
    let _ := μ.isotypic_nontrivial_of_occurs (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction low.1
    obtain ⟨⟨v, hv⟩, hn⟩ := exists_ne (0 : μ.isotypic (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction)
    obtain ⟨x, rfl⟩ := E.surjective v
    exact leviType_occurs_of_mem_isotypic ⟨δ.dim, δ.action, δ.simple⟩ J.coaction
      ((h x).mpr hv) (fun hz ↦ hn (Subtype.ext (by simp [hz])))
  | @product B A l _ _ _ _ _ _ P₂ _ γ W Q _ C I hμ hω axes L real irr weights =>
    let Z := I.selectedLevi h23
    have shift (i) : C.noncompactShift (B[p,q] (e i)) = 0 :=
      quaternionic_noncompactShift_coordinate_zero C _ ((axes _).mpr ⟨i, rfl⟩)
    have res (i) : Z.lowestWeight (B[p,q] (e i)) = ω (B[p,q] (e i)) := by
      exact (add_eq_left.mpr (shift i)).symm.trans
        (DFunLike.congr_fun (Z.weight_shift.symm.trans hω) _)
    let ξ₀ : W[p,q] := Z.lowestWeight
    obtain ⟨σ, hσ⟩ := weights Z.lowestType ξ₀ Z.lowest.2.1
    obtain ⟨occ, place⟩ := product_positions I hμ hω L (quaternionicCompactRealization r t)
      real irr δ σ (hσ _ _ hδ ξ₀ (fun i ↦ (res i).trans (base i))
        (by rw [sub_self]; exact fun _ _ ↦ rfl))
    refine ⟨occ, fun τ ν Δ hτ he hΔ ↦ place τ Δ (hσ _ _ hτ (ξ₀ + Δ) ?_ ?_)⟩
    · exact fun i ↦ (congrArg (· + Δ (B[p,q] (e i))) (res i)).trans (he i)
    · rwa [add_sub_cancel_left]

end ClassicalFPP.SectionFive
