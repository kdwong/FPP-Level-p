import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSevenCoveredForms

/-! Transfer through a possibly nontrivial central quotient of
the compact factors in a Levi. -/

noncomputable section
open Langlands.HarishChandra

open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionFive ClassicalFPP.SectionSix
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A₀ g} [ρP : P.pairCoordinates.Presentation]
  {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {R : GKCoordinates (ℂ ⊗[ℝ] A) l} [R.Presentation]

/-- A residual factor of a spin Levi can be given on the product
of two covering groups. A common central kernel is permitted. -/
inductive SpinPosition (D : CompactWeightData P) (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (η Δ : Module.Dual ℂ D.h) (h23 : ABPTV.Theorem23Statement P)
    (γ : PairConjugation R) (J : Representations.{0} R) (δ τ : CompactType A) : Prop where
  | ordinary (pos : ResidualPosition D X μ η Δ h23 γ J δ τ)
  | cover {B A₂ l₂ : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing l₂] [LieAlgebra ℂ l₂] {R₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) l₂} [R₂.Presentation]
      {γ₂ : PairConjugation R₂} {W : Representations.{0} R₂}
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
      (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (hη : I.weight = η)
      (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
        γ γ₂ (I.selectedLevi h23).inducing J W)
      (real : CompactRealization γ₂) (irr : W.IsIrreducible)
      (σ : CompactType A₂) (occ : σ.Occurs W.coaction)
      (T : LeviCompactType B)
      (hU : IsRationalProductCompactType δ σ (L.liftType (I.selectedLevi h23).lowestType))
      (hT : IsRationalProductCompactType τ σ (L.liftType T))
      (shifted : C.IsLeviHighestWeight T ((I.selectedLevi h23).lowestWeight + Δ))

theorem SpinPosition.indefinite {D : CompactWeightData P} {X : HC.{0} ρP.pair}
    {μ : CompactType A₀} {η Δ : Module.Dual ℂ D.h} {h23 : ABPTV.Theorem23Statement P}
    {γ : PairConjugation R} {J : Representations.{0} R} {δ τ : CompactType A}
    (pos : SpinPosition D X μ η Δ h23 γ J δ τ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ) (hJ : J.IsIrreducible)
    (hadm : HasFiniteMultiplicities J.coaction) (pts : CompactRealization γ)
    (hsigns : ResidualSigns γ J δ τ)
    (hdom : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q), C.compactDominant (η + Δ))
    (hneighbor : ∃ θ, D.IsHighestWeight θ (η + Δ) ∧ D.IsNeighbor μ θ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  cases pos with
  | ordinary pos => exact pos.indefinite H hH hlow hJ hadm pts hsigns hdom hneighbor
  | cover I hμ hη L real irr σ occ T hU hT shifted =>
    obtain ⟨θ,hw,hn⟩ := hneighbor
    obtain ⟨F,u,v,huv⟩ := hsigns
    have hF : F.toForm ≠ 0 := by
      intro he
      rw [he] at huv
      change (0 : ℂ).re * (0 : ℂ).re < 0 at huv
      simp at huv
    obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H,hH⟩
    have hb' : b.toForm ≠ 0 := by
      intro he
      let _ := (I.selectedLevi h23).irreducible.1
      obtain ⟨y,hy⟩ := exists_ne (0 : (I.selectedLevi h23).inducing.V)
      exact hy (hb.1 y (fun z ↦ by rw [he]; rfl))
    obtain ⟨w,_,r,hr,he,ht⟩ := L.slice b hb' hJ hadm pts irr real F hF σ occ
    let u' := L.tensor (u.val ⊗ₜ[ℂ] w)
    let v' := L.tensor (v.val ⊗ₜ[ℂ] w)
    have hu := ht δ (I.selectedLevi h23).lowestType hU _ u.property
    have hv := ht τ T hT _ v.property
    have hp : (b.toForm u' u').re * (b.toForm v' v').re < 0 := by
      unfold u' v'
      rw [he,he]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        mul_mul_mul_comm r _ r]
      exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hr) huv
    have hv' : v' ≠ 0 := by intro hz; simp [hz] at hp
    subst μ η
    exact I.first_level_indefinite h23 H hH b hb T θ Δ
      (leviType_occurs_of_mem_isotypic _ _ hv hv') shifted (hdom _) hw hn
      ⟨u',hu⟩ ⟨v',hv⟩ hp

end ClassicalFPP.SectionSeven
