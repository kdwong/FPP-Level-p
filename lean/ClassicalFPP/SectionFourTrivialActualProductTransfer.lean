import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourTrivialAmbient
import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.SectionFourReductiveHermitianFactors

noncomputable section
open Langlands.HarishChandra

open LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem sign_pair_scale {x y u v c : ℝ} (hc : c ≠ 0)
    (h : x * y < 0) (hu : u = c*x) (hv : v = c*y) : u*v < 0 := by
  rw [hu,hv,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) h

private theorem right_nonzero_of_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u v : V)
    (h : (b u u).re * (b v v).re < 0) : v ≠ 0 := by
  rintro rfl
  simp at h

variable {n : ℕ}
variable {A₁ A₂ B g₁ g₂ K₁ K₂ : Type}
    [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [Group K₂]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]

variable {Q : ProperThetaStableParabolic (originalSymplecticCartanPair (n + 1)) B}
    {C : BottomLayerCartan (originalNativeCompactWeightData (n + 1)) Q}
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))

local notation "Z" => (I.selectedLevi h23).inducing
local notation "Γ" => Q.leviPairConjugation C.realAdjoint

/-- The two residual signs, on the prescribed factor of the selected
Levi module, give first-level ambient indefiniteness for the restored
strip. The two Levi vectors use the same spectator vector. -/
theorem trivialLine_first_level_of_prescribed_product
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    {J : Representations P₁} {W : Representations P₂}
    {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    (L : LeviProductPresentation Γ γ₁ γ₂ Z J W)
    (hJ : J.IsIrreducible) (hadm : HasFiniteMultiplicities J.coaction) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hr₁ : ∀ k, γ₁.coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (hss₁ : Representation.IsSemisimpleRepresentation ((pointRepresentation J.coaction).comp ε₁))
    (hss₂ : Representation.IsSemisimpleRepresentation ((pointRepresentation W.coaction).comp ε₂))
    (δ τ : CompactType A₁) (σ : CompactType A₂)
    (hδ : δ.Occurs J.coaction) (hσ : σ.Occurs W.coaction)
    (p₁ : (Fin δ.dim → ℂ) →ₗ⋆[ℂ] (Fin δ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp₁ : p₁.IsSymm) (hpos₁ : ∀ v, v ≠ 0 → 0 < (p₁ v v).re)
    (hinv₁ : ∀ k v w, p₁ (atPoint (ε₁ k).ofConv δ.action v)
      (atPoint (ε₁ k).ofConv δ.action w) = p₁ v w)
    (p₂ : (Fin σ.dim → ℂ) →ₗ⋆[ℂ] (Fin σ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp₂ : p₂.IsSymm) (hpos₂ : ∀ v, v ≠ 0 → 0 < (p₂ v v).re)
    (hinv₂ : ∀ k v w, p₂ (atPoint (ε₂ k).ofConv σ.action v)
      (atPoint (ε₂ k).ofConv σ.action w) = p₂ v w)
    (h : J.InvariantHermitianForm γ₁)
    (u : δ.isotypic J.coaction) (v : τ.isotypic J.coaction)
    (hsigns : (h.toForm u u).re * (h.toForm v v).re < 0)
    (δP τP : CompactType (A₁ ⊗[ℝ] A₂))
    (hδP : IsRationalProductCompactType δ σ δP) (hτP : IsRationalProductCompactType τ σ τP)
    (lo : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δP).action
      Hom ℂ B (Fin (I.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (productLeviCompactType L.coordinates δP).dim → ℂ))
    (hlo : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δP).action
      Function.Surjective lo)
    {μ ν : Fin (n + 1) → ℤ} (hstrip : IsHorizontalTwoStrip μ ν)
    (hμ : I.weight = originalNativeCompactWeight (n + 1) (fun a ↦ (μ a : ℂ)))
    (hweight : C.IsLeviHighestWeight (productLeviCompactType L.coordinates τP)
      ((I.selectedLevi h23).lowestWeight +
        Sub.sub (α := C.Weight) (originalNativeCompactWeight (n + 1) (fun a ↦ (ν a : ℂ))) I.weight)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X) := by
  have hbnz : b.toForm ≠ 0 := by
    intro he
    letI := (I.selectedLevi h23).irreducible.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (Z).V)
    exact hx (hb.1 x (fun y ↦ by rw [he]; rfl))
  have hhnz : h.toForm ≠ 0 := by
    intro he
    rw [he] at hsigns
    simpa only [LinearMap.zero_apply, Complex.zero_re, zero_mul, lt_self_iff_false] using hsigns
  obtain ⟨w, _, c, hc, hform, htype⟩ := L.spectator_slice_of_scalar b hbnz
    (fun H G hH hG ↦ Representations.InvariantHermitianForm.pair_forms_scalar_of_positive_compact_type
      ε₁ hε₁ hr₁ H G hJ hadm hH hG hss₁ δ hδ p₁ hp₁ hinv₁ hpos₁)
    ε₁ hε₁ ε₂ hε₂ h hhnz σ
    (fun H hH ↦ Representations.InvariantHermitianForm.pair_occurring_type_nonisotropic_of_positive_compact_type
      ε₂ hε₂ hr₂ H hW hH hss₂ σ hσ p₂ hp₂ hinv₂ hpos₂)
  let T := productLeviCompactType L.coordinates τP
  let uZ : (I.selectedLevi h23).lowestType.isotypic (Z).coaction :=
    ⟨L.tensorMap (u.val ⊗ₜ[ℂ] w), leviCompactType_isotypic_le_of_type_surjection
      (I.selectedLevi h23).lowestType (productLeviCompactType L.coordinates δP)
      Z lo hlo (htype δ δP hδP u.val u.property)⟩
  let vZ : T.isotypic (Z).coaction :=
    ⟨L.tensorMap (v.val ⊗ₜ[ℂ] w), htype τ τP hτP v.val v.property⟩
  have hdiag (x : J.V) :
      (b.toForm (L.tensorMap (x ⊗ₜ[ℂ] w)) (L.tensorMap (x ⊗ₜ[ℂ] w))).re =
        c * (h.toForm x x).re := by
    rw [hform]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hprod : (b.toForm uZ uZ).re * (b.toForm vZ vZ).re < 0 :=
    sign_pair_scale hc hsigns (hdiag u.val) (hdiag v.val)
  have hvZ : vZ.val ≠ 0 := right_nonzero_of_pair b.toForm uZ.val vZ.val hprod
  have hT := leviType_occurs_of_mem_isotypic T (Z).coaction vZ.property hvZ
  have transfer :=
    @trivialLine_first_level_of_selected_signs n B _ _ Q C X
      I h23 μ ν hstrip hμ H hH b hb T
  refine transfer ?_ ?_ uZ vZ ?_
  · exact hT
  · exact hweight
  · exact hprod

end ClassicalFPP.SectionFour
