import AlgebraicFPP.PairNormalization
import ClassicalFPP.SectionNineBranching

/-! The invariant Hermitian form on two summands interchanged by a reflection. -/
noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open ABPTV RationalComodule

section
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

theorem two_summands_nondegenerate (J T : V →ₗ[ℂ] U)
    (he : Function.Bijective fun v ↦ (J v,T v))
    (F : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hf : F.Nondegenerate)
    (G : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hg : ∀ v w, G v w = F (J v) (J w) + F (T v) (T w)) :
    G.Nondegenerate := by
  constructor
  · intro v hv
    apply he.1
    change (J v,T v) = (J 0,T 0)
    rw [map_zero,map_zero]
    refine Prod.ext (hf.1 (J v) ?_) (hf.1 (T v) ?_)
    · intro x
      obtain ⟨w,hw⟩ := he.2 (x,0)
      have e := (hg v w).symm.trans (hv w)
      rwa [show J w = x from congrArg Prod.fst hw,
        show T w = 0 from congrArg Prod.snd hw,map_zero,add_zero] at e
    · intro x
      obtain ⟨w,hw⟩ := he.2 (0,x)
      have e := (hg v w).symm.trans (hv w)
      rwa [show J w = 0 from congrArg Prod.fst hw,
        show T w = x from congrArg Prod.snd hw,map_zero,zero_add] at e
  · intro v hv
    apply he.1
    change (J v,T v) = (J 0,T 0)
    rw [map_zero,map_zero]
    refine Prod.ext (hf.2 (J v) ?_) (hf.2 (T v) ?_)
    · intro x
      obtain ⟨w,hw⟩ := he.2 (x,0)
      have e := (hg w v).symm.trans (hv w)
      rwa [show J w = x from congrArg Prod.fst hw,
        show T w = 0 from congrArg Prod.snd hw,map_zero,LinearMap.zero_apply,add_zero] at e
    · intro x
      obtain ⟨w,hw⟩ := he.2 (0,x)
      have e := (hg w v).symm.trans (hv w)
      rwa [show J w = 0 from congrArg Prod.fst hw,
        show T w = x from congrArg Prod.snd hw,map_zero,LinearMap.zero_apply,zero_add] at e

end

variable {A l U : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates (ℂ ⊗[ℝ] A) l}
  (R : P.Presentation) {γ : PairConjugation P}
  {Z : HC.{0} R.pair} [AddCommGroup U] [Module ℂ U]

/-- The sign is chosen on the full compact isotypic space. At least one
of its two projections has positive value, and a reflection exchanges
the projections without changing the isotypic space. -/
theorem normalize_induced (K : CompactRealization A)
    (hreal : ∀ k, γ.coordinate.point (K.complexPoints k) = K.complexPoints k)
    (δ : CompactType A) (hδ : δ.Occurs (inCoordinates R Z).coaction)
    (J : Z.obj.V →ₗ[ℂ] U) (r : R.K)
    (he : Function.Bijective fun v ↦ (J v,J (Z.obj.compactAction r v)))
    (F : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hf : F.Nondegenerate)
    (G : (inCoordinates R Z).InvariantHermitianForm γ)
    (hg : ∀ v w, G.toForm v w = F (J v) (J w) +
      F (J (Z.obj.compactAction r v)) (J (Z.obj.compactAction r w))) :
    ∃ (B : (inCoordinates R Z).InvariantHermitianForm γ) (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ),
      B.toForm.Nondegenerate ∧ (H = F ∨ H = -F) ∧
      ExtendedForm Z.obj.compactAction J (fun v ↦ (B.toForm v v).re) (fun v ↦ (H v v).re) ∧
      (∃ u ∈ δ.isotypic (inCoordinates R Z).coaction, 0 < (B.toForm u u).re) ∧
      ∃ u ∈ isotypic (R.action δ.action) Z.obj.compactAction, 0 < (H (J u) (J u)).re := by
  have hn := two_summands_nondegenerate J (J.comp (Z.obj.compactAction r)) he F hf G.toForm hg
  obtain ⟨B,hB,hs,hp⟩ := normalized_pair K hreal G hn δ hδ
  obtain ⟨H,hH,hsum⟩ : ∃ H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ, (H = F ∨ H = -F) ∧
      ∀ v, (B.toForm v v).re = (H (J v) (J v)).re +
        (H (J (Z.obj.compactAction r v)) (J (Z.obj.compactAction r v))).re := by
    rcases hs with hs|hs
    · exact ⟨F,Or.inl rfl,fun v ↦ by rw [hs,hg,Complex.add_re]⟩
    exact ⟨-F,Or.inr rfl,fun v ↦ by
      simp only [hs,LinearMap.neg_apply,hg,Complex.neg_re,Complex.add_re,neg_add]⟩
  refine ⟨B,H,hB,hH,Or.inr ⟨r,hsum⟩,hp,?_⟩
  rw [← inCoordinates_isotypic] at hp
  obtain ⟨u,hu,hpos⟩ := hp
  rw [hsum] at hpos
  rcases lt_or_ge 0 (H (J u) (J u)).re with hu'|hu'
  · exact ⟨u,hu,hu'⟩
  exact ⟨Z.obj.compactAction r u,compact_stable r u hu,
    lt_of_lt_of_le hpos (add_le_of_nonpos_left hu')⟩

end ClassicalFPP.SectionNine
