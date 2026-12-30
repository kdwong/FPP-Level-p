import AlgebraicFPP.PairedCentralCharacters
import AlgebraicFPP.SphericalForm

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
    {Γ : PairConjugation P} {J : HC.{0} R.pair} {X Y : GK.{0} R.pair}
    {χ ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}

/-- The character of the representation paired with $X$ agrees with
the character of any nondegenerate Hermitian subquotient carrying
the distinguished compact fixed line. -/
theorem character_of_paired_quotient
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hY : HasInfinitesimalCharacter Y.lieAction χ)
    (hJ : HasInfinitesimalCharacter J.obj.lieAction ψ)
    {C : HC.{0} R.pair} (j : C.obj ⟶ X) (q : C ⟶ J)
    (hq : Function.Surjective (GK.linear q.hom))
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate)
    (u : C.obj.V) (hu : ∀ k, C.obj.compactAction k u = u)
    (hline : ∀ x, (∀ k, C.obj.compactAction k x = x) → ∃ a : ℂ, x = a • u)
    (hne : GK.linear q.hom u ≠ 0)
    (B : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
    (hB : ∀ (Z : l) v w, B (Y.lieAction Z v) w = B v (- X.lieAction (Γ.lie Z) w))
    (y : Y.V) (hk : ∀ k v, B y (X.compactAction k v) = B y v)
    (hb : B y (GK.linear j u) = 1) : χ = ψ := by
  have hne' := fixed_quotient_norm_ne_zero R ha q hq H hH u hu hline hne
  obtain ⟨r,hr,_⟩ := unique_real_normalization R H _ hne'
  let F := pairFormRealScale H r
  let s := (B y).comp (GK.linear j)
  have hs (k : R.K) (v : C.obj.V) : s (C.obj.compactAction k v) = s v := by
    simp only [s,LinearMap.comp_apply,GK.group,hk]
  have he := fixed_quotient_row R ha q F u hu hline s hs (hb.trans hr.symm)
  refine paired_central_characters Y.lieAction J.obj.lieAction C.obj.lieAction Γ.lie
    (B.compl₂ (GK.linear j)) (F.toForm.compl₂ (GK.linear q.hom))
    ?_ ?_ hY hJ y (GK.linear q.hom u) he u (show B y (GK.linear j u) ≠ 0 by rw [hb]; exact one_ne_zero)
  · intro Z v w
    simp only [LinearMap.compl₂_apply,hB,map_neg,GK.lie]
  · intro Z v w
    simp only [LinearMap.compl₂_apply,map_neg,GK.lie]
    simpa only [map_neg] using F.lieInvariant Z v (GK.linear q.hom w)

end ClassicalFPP.ABPTV
