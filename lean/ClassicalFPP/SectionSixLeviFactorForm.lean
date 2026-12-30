import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.RealPointHermitianPairForm

/-! Invariant forms on an individual factor of the selected Levi. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing


open WithConv TauCeti.Comodule SectionThree SectionFour SectionFive LieAlgebra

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

/-- An invariant form on the original Levi gives one on each prescribed
factor. Only the first factor is required to be irreducible and admissible. -/
theorem factor_form (L : LeviProductPresentation Γ γ₁ γ₂ Z J W)
    (b : Z.InvariantHermitianForm Γ) (hb : b.toForm ≠ 0)
    (hJ : J.IsIrreducible) (ha : HasFiniteMultiplicities J.coaction)
    (real : CompactRealization γ₁) :
    ∃ F : J.InvariantHermitianForm γ₁, F.toForm.Nondegenerate := by
  letI := L.productModule.coaction
  letI := corestrictRationalComodule («C» := B) («D» := Bprod)
    L.coordinates.toBialgHom.toCoalgHom Z.coaction
  let f := L.intoOriginal.toLinearMap
  let H : L.productModule.InvariantHermitianForm L.conjugation :=
    { toForm := (b.toForm.compl₂ f).comp f
      hermitian := ⟨fun x y ↦ b.hermitian.eq (f x) (f y)⟩
      lieInvariant := by
        intro z x y
        change b.toForm (L.intoOriginal (L.productModule.action z x)) (L.intoOriginal y) =
          b.toForm (L.intoOriginal x) (L.intoOriginal (-L.productModule.action (L.conjugation.lie z) y))
        rw [map_neg, L.into_lie, L.into_lie, L.lie_conjugation]
        exact b.lieInvariant _ _ _
      compactInvariant := by
        intro p x y
        change b.toForm
          (L.intoOriginal (@atPoint Bprod _ _ _ _ _ (L.conjugation.coordinate.point p).ofConv
            L.productModule.coaction x))
          (L.intoOriginal (@atPoint Bprod _ _ _ _ _ p.ofConv L.productModule.coaction y)) = _
        rw [L.into_compact, L.into_compact]
        have e := b.compactInvariant (toConv (p.ofConv.comp L.coordinates.toBialgHom.toAlgHom))
          (L.intoOriginal x) (L.intoOriginal y)
        rw [coordinatePoint_pull_conjugation (C := B) (D := Bprod)
          L.coordinates.toBialgHom Γ.coordinate L.conjugation.coordinate L.compact_conjugation] at e
        exact e }
  have hn : H.toForm ≠ 0 := by
    intro he
    apply hb
    ext x y
    obtain ⟨x, rfl⟩ := L.into_bijective.2 x
    obtain ⟨y, rfl⟩ := L.into_bijective.2 y
    exact congrArg (fun F : L.productModule.V →ₗ⋆[ℂ] L.productModule.V →ₗ[ℂ] ℂ ↦ F x y) he
  obtain ⟨ε, hs, hc, hr⟩ := real
  obtain ⟨F, _, hF, _⟩ := reductiveProduct_hermitian_forms_of_equiv γ₁ γ₂ L.conjugation
    L.product_conjugation L.productModule H hn ε hs hc hr J W hJ ha L.into_tensor
    L.tensor_bijective L.tensor_lie
  exact ⟨F, Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible ε hs hr F hJ hF⟩

/-- Identification of a specified factor of a Levi representation,
with no hypotheses concerning signatures or compact types. -/
inductive IsLeviFactor (Γ : PairConjugation P) (Z : Representations.{0} P)
    (γ₁ : PairConjugation P₁) (J : Representations.{0} P₁) : Prop where
  | mk {A₂ g₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing g₂] [LieAlgebra ℂ g₂] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
      {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
      (presentation : LeviProductPresentation Γ γ₁ γ₂ Z J W)

theorem IsLeviFactor.hermitian (L : IsLeviFactor Γ Z γ₁ J)
    (hZ : Z.IsIrreducible) (b : Z.InvariantHermitianForm Γ) (hb : b.toForm.Nondegenerate)
    (hJ : J.IsIrreducible) (ha : HasFiniteMultiplicities J.coaction)
    (real : CompactRealization γ₁) :
    ∃ F : J.InvariantHermitianForm γ₁, F.toForm.Nondegenerate := by
  obtain ⟨L⟩ := L
  apply factor_form L b _ hJ ha real
  intro he
  let _ := hZ.1
  obtain ⟨x, hx⟩ := exists_ne (0 : Z.V)
  exact hx (hb.1 x fun y ↦ by rw [he]; rfl)

end ClassicalFPP.SectionSix
