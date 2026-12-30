import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourProposition45
import ClassicalFPP.SectionThreeLeviProductTransfer

/-! Bottom-layer transfer of the two residual signs in Proposition 4.5. -/

noncomputable section
open Langlands.HarishChandra

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

open SectionThree

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- Opposite signs on the residual lowest and detecting isotypic spaces. -/
def MovingSignResidualSigns {r : ℕ}
    (Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r)) : Prop :=
  ∃ F : Y.InvariantHermitianForm (originalSymplecticPairConjugation r),
    F.toForm.Nondegenerate ∧
    (∃ u : δ.isotypic Y.coaction, 0 < (F.toForm u u).re) ∧
    ∃ v : τ.isotypic Y.coaction, (F.toForm v v).re < 0

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "ω" => originalNativeCompactWeight (n + 1)

set_option maxHeartbeats 1600000 in
/-- The exterior inequalities of Lemma 4.4 place the detecting product
type in the ambient first noncompact level. A nonisotropic vector in the
exterior lowest type transfers both residual signs through the same
product presentation of the selected Levi. -/
theorem moving_sign_first_level_of_residual_signs
    {B A₁ A₂ g₁ g₂ K₁ K₂ : Type}
    [CommRing B] [HopfAlgebra ℂ B]
    [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [T2Space K₂] [CompactSpace K₂]
    [MeasurableSpace K₂] [BorelSpace K₂]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
    {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    {Q : ProperThetaStableParabolic (P) B} [Q.ambientPair.Presentation] {C : BottomLayerCartan (D) Q}
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (P))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (μ : Fin (n + 1) → ℤ) (hμ : I.weight = ω (fun i ↦ (μ i : ℂ)))
    {η τ₀ : Fin (centralRank μ) → ℤ} (hAmbient : SignAmbientOccurrence μ η τ₀)
    (Y : Representations.{0} P₁) (W : Representations.{0} P₂)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      γ₁ γ₂ (I.selectedLevi h23).inducing Y W)
    (hY : Y.IsIrreducible) (hYadm : HasFiniteMultiplicities Y.coaction) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (hsep₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hr₁ : ∀ k, γ₁.coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hsep₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hc₂ : ∀ a, Continuous fun k ↦ (ε₂ k).ofConv a)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (F : Y.InvariantHermitianForm γ₁)
    (δ τ : CompactType A₁) (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (δp τp : CompactType (A₁ ⊗[ℝ] A₂))
    (hδp : IsRationalProductCompactType δ σ δp) (hτp : IsRationalProductCompactType τ σ τp)
    (δmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      Hom ℂ B (Fin (I.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (productLeviCompactType L.coordinates δp).dim → ℂ))
    (hδmap : letI := (I.selectedLevi h23).lowestType.action
      letI := (productLeviCompactType L.coordinates δp).action
      Function.Surjective δmap)
    (hτweight : C.IsLeviHighestWeight (productLeviCompactType L.coordinates τp)
      ((I.selectedLevi h23).lowestWeight +
        Sub.sub (α := C.Weight) (ω (fun i ↦ (Classical.choose hAmbient i : ℂ))) I.weight))
    (u : δ.isotypic Y.coaction) (v : τ.isotypic Y.coaction)
    (hu : 0 < (F.toForm u u).re) (hv : (F.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X) := by
  have hbnz : b.toForm ≠ 0 := by
    intro hz
    letI := (I.selectedLevi h23).irreducible.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (I.selectedLevi h23).inducing.V)
    have hzₓ := DFunLike.congr_fun hz x
    exact hx (hb.1 x (fun y ↦ DFunLike.congr_fun hzₓ y))
  have hFnz : F.toForm ≠ 0 := by
    intro hz
    simpa only [hz, LinearMap.zero_apply, Complex.zero_re, lt_self_iff_false] using hu
  obtain ⟨w, _, c, hc, hform, htypes⟩ := L.spectator_slice b hbnz hY hYadm hW
    ε₁ hsep₁ hc₁ hr₁ ε₂ hsep₂ hc₂ hr₂ F hFnz σ hσ
  let T := productLeviCompactType L.coordinates τp
  let u' : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction :=
    ⟨L.tensorMap (u.val ⊗ₜ[ℂ] w), leviCompactType_isotypic_le_of_type_surjection
      (I.selectedLevi h23).lowestType (productLeviCompactType L.coordinates δp)
      (I.selectedLevi h23).inducing δmap hδmap (htypes δ δp hδp u u.property)⟩
  let v' : T.isotypic (I.selectedLevi h23).inducing.coaction :=
    ⟨L.tensorMap (v.val ⊗ₜ[ℂ] w), htypes τ τp hτp v v.property⟩
  have hdiag (x : Y.V) :
      (b.toForm (L.tensorMap (x ⊗ₜ[ℂ] w)) (L.tensorMap (x ⊗ₜ[ℂ] w))).re =
        c * (F.toForm x x).re := by
    rw [hform]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hv' : (v' : (I.selectedLevi h23).inducing.V) ≠ 0 := by
    intro hz
    have he := hdiag v
    change (b.toForm v' v').re = _ at he
    simp only [hz, map_zero, LinearMap.zero_apply, Complex.zero_re] at he
    exact (mul_ne_zero hc (ne_of_lt hv)) he.symm
  have hT := leviType_occurs_of_mem_isotypic T (I.selectedLevi h23).inducing.coaction v'.property hv'
  apply moving_sign_first_level_of_selected_signs I h23 μ hμ hAmbient H hH b hb T hT hτweight u' v'
  change (b.toForm (L.tensorMap (u.val ⊗ₜ[ℂ] w)) _).re *
    (b.toForm (L.tensorMap (v.val ⊗ₜ[ℂ] w)) _).re < 0
  rw [hdiag, hdiag, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) (mul_neg_of_pos_of_neg hu hv)

end ClassicalFPP.SectionFour
