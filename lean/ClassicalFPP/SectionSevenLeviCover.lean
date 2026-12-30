import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionSevenTypeDescent
import ClassicalFPP.SectionSevenPairCover

/-! A product covering of a Levi. In the spin case the two
compact factors may share a central involution. Injectivity of
pullback on coordinate functions suffices for descent. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven
section Cover

variable {B C g h : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q}

/-- Passage to a covering pair pulls the rational coaction back along
the map of coordinate algebras. -/
theorem PairCover.pull_coaction (F : PairCover Γ γ) (Z : Representations.{0} P) :
    (F.pull Z).coaction = corestrictRationalComodule F.coordinates.toCoalgHom Z.coaction :=
  pairCoordinateTransport_coaction P Q F.coordinates F.lie.toLieHom F.inclusion F.adjoint F.points Z

end Cover

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂

/-- A product presentation after pullback. The Lie algebra map is
an isomorphism, and the group map need only have dense image in
the sense of the injectivity of the coordinate homomorphism. -/
structure LeviCover (Γ : PairConjugation P) (γ₁ : PairConjugation P₁)
    (γ₂ : PairConjugation P₂) (Z : Representations.{0} P)
    (J : Representations.{0} P₁) (W : Representations.{0} P₂) where
  conjugation : PairConjugation (B := Bprod) (g := g₁ × g₂) Pprod
  compatible : ProductConjugationCompatibility γ₁ γ₂ conjugation
  map : PairCover Γ conjugation
  tensor : letI := productRationalTensor J.coaction W.coaction
    letI := (map.pull Z).coaction
    Hom ℂ Bprod (J.V ⊗[ℂ] W.V) (map.pull Z).V
  bijective : Function.Bijective tensor
  action : ∀ z t v w, tensor (J.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action t w) =
      (map.pull Z).action (z,t) (tensor (v ⊗ₜ[ℂ] w))

namespace LeviCover

variable (L : LeviCover Γ γ₁ γ₂ Z J W)

abbrev pull : Representations.{0} (Pprod) := L.map.pull Z

/-- A compact type considered as a type of the covering group. -/
abbrev liftType (τ : LeviCompactType B) : CompactType (A₁ ⊗[ℝ] A₂) :=
  liftedType L.map.coordinates.toCoalgHom L.map.injective τ

theorem liftType_isotypic (τ : LeviCompactType B) :
    (L.liftType τ).isotypic L.pull.coaction = τ.isotypic Z.coaction := by
  unfold pull
  rw [L.map.pull_coaction Z]
  exact τ.isotypic_corestrict L.map.coordinates.toCoalgHom L.map.injective Z.coaction

/-- Only compact types that occur in the pullback are descended. -/
theorem descends (T : CompactType (A₁ ⊗[ℝ] A₂)) (hT : T.Occurs L.pull.coaction) :
    ∃ τ : LeviCompactType B, τ.Occurs Z.coaction ∧ L.liftType τ = T := by
  unfold pull at hT
  rw [L.map.pull_coaction Z] at hT
  exact levi_type_descends L.map.coordinates.toCoalgHom L.map.injective Z.coaction T hT

theorem pull_form (H : Z.InvariantHermitianForm Γ) :
    ∃ G : L.pull.InvariantHermitianForm L.conjugation, G.toForm = H.toForm :=
  L.map.pull_form Z H

end LeviCover
end ClassicalFPP.SectionSeven
