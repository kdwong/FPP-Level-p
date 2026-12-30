import ClassicalFPP.SectionSevenLeviCover

/-! The sign comparison for a Levi with a covering product.
Both factors are algebraic modules. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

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

namespace LeviCover

variable (L : LeviCover Γ γ₁ γ₂ Z J W)
  (b : Z.InvariantHermitianForm Γ) (hb : b.toForm ≠ 0)
  (hJ : J.IsIrreducible) (ha : HasFiniteMultiplicities J.coaction)
  (points : CompactRealization γ₁)

include L hb hJ ha points in
/-- The given Hermitian form induces one on the first factor. -/
theorem factor_form :
    ∃ F : J.InvariantHermitianForm γ₁, F.toForm.Nondegenerate := by
  obtain ⟨G,he⟩ := L.pull_form b
  obtain ⟨k,hs,hc,hr⟩ := points
  obtain ⟨F,_,hF,_⟩ := reductiveProduct_hermitian_forms_of_equiv γ₁ γ₂ L.conjugation
    L.compatible L.pull G (by rwa [he]) k hs hc hr J W hJ ha L.tensor L.bijective L.action
  exact ⟨F,Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible k hs hr F hJ hF⟩

include hb hJ ha points in
/-- The same exterior vector and the same real scalar compare the
forms on every compact type descending to the original Levi. -/
theorem slice (hW : W.IsIrreducible) (pts : CompactRealization γ₂)
    (F : J.InvariantHermitianForm γ₁) (hF : F.toForm ≠ 0)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction) :
    ∃ w ∈ σ.isotypic W.coaction, ∃ c : ℝ, c ≠ 0 ∧
      (∀ x y, b.toForm (L.tensor (x ⊗ₜ[ℂ] w)) (L.tensor (y ⊗ₜ[ℂ] w)) =
        (c : ℂ) * F.toForm x y) ∧
      ∀ (τ : CompactType A₁) (T : LeviCompactType B),
        IsRationalProductCompactType τ σ (L.liftType T) → ∀ x ∈ τ.isotypic J.coaction,
          L.tensor (x ⊗ₜ[ℂ] w) ∈ T.isotypic Z.coaction := by
  obtain ⟨G,he⟩ := L.pull_form b
  obtain ⟨k,hs,hc,hr⟩ := points
  obtain ⟨l,hs',hc',hr'⟩ := pts
  obtain ⟨w,hw,r,hr₀,hform,ht⟩ := reductiveProduct_spectator_slice γ₁ γ₂ L.conjugation
    L.compatible L.pull G (by rwa [he]) k hs hc hr J W hJ ha L.tensor L.bijective L.action
    F hF hW l hs' hc' hr' σ hσ
  refine ⟨w,hw,r,hr₀,?_,?_⟩
  · rw [he] at hform
    exact hform
  intro τ T hT x hx
  rw [← L.liftType_isotypic]
  exact ht τ (L.liftType T) hT x hx

end LeviCover
end ClassicalFPP.SectionSeven
