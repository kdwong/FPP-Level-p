import ClassicalFPP.SectionSevenLeviCover
import ClassicalFPP.CompactTypeExistence

/-! Descent of the actual product of two occurring rational
compact types, for arbitrary compact coordinate algebras. -/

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

/-- No independent descent condition on the detecting type is
necessary. Its occurrence, together with that of the fixed exterior
type, forces the shared kernel to act trivially on their product. -/
theorem product_type (k₁ : CompactRealization γ₁) (k₂ : CompactRealization γ₂)
    {τ : CompactType A₁} {σ : CompactType A₂}
    (hτ : τ.Occurs J.coaction) (hσ : σ.Occurs W.coaction) :
    ∃ T : LeviCompactType B, T.Occurs Z.coaction ∧
      IsRationalProductCompactType τ σ (L.liftType T) := by
  obtain ⟨p,hp,_,_⟩ := k₁
  obtain ⟨q,hq,_,_⟩ := k₂
  obtain ⟨θ,E,hE⟩ := exists_rationalProductCompactType p q hp hq τ σ
  let _ := τ.isotypic_nontrivial_of_occurs J.coaction hτ
  let _ := σ.isotypic_nontrivial_of_occurs W.coaction hσ
  obtain ⟨x,hx⟩ := exists_ne (0 : τ.isotypic J.coaction)
  obtain ⟨y,hy⟩ := exists_ne (0 : σ.isotypic W.coaction)
  have ht := tmul_mem_rational_isotypic_product p q hp hq τ σ θ E hE J.coaction W.coaction
    x.property y.property
  have hm : L.tensor (x.val ⊗ₜ[ℂ] y.val) ∈ θ.isotypic L.pull.coaction :=
    rationalCompactType_isotypic_map_le (productRationalTensor J.coaction W.coaction)
      L.pull.coaction L.tensor θ ⟨_,ht,rfl⟩
  have hn : L.tensor (x.val ⊗ₜ[ℂ] y.val) ≠ 0 := by
    intro h
    have ht₀ : x.val ⊗ₜ[ℂ] y.val = 0 := L.bijective.1 (h.trans (map_zero L.tensor).symm)
    have hy₀ : y.val ≠ 0 := fun he ↦ hy (Subtype.ext he)
    obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℂ hy₀
    have h₀ := congrArg (LinearMap.tensorComponent a) ht₀
    rw [LinearMap.tensorComponent_tmul,ha,one_smul,map_zero] at h₀
    exact hx (Subtype.ext h₀)
  obtain ⟨T,hT,hθ⟩ := L.descends θ
    (rationalCompactType_occurs_of_isotypic_ne_zero L.pull.coaction θ hm hn)
  refine ⟨T,hT,?_⟩
  rw [hθ]
  exact ⟨E,hE⟩

end LeviCover
end ClassicalFPP.SectionSeven
