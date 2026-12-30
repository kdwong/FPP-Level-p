import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.NormalizedParabolicCoinvariantAdjunction
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.HomAlongCoaction

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]


local notation "Res" => restrictCompactFunctor Q.compactPairRestriction

local notation "K" hC => P.compactLiePair hC
local notation "Rk" hC => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)

/-- The ambient projective coefficient obtained by induction from
the full compact pair. -/
abbrev ambientCompactInduction
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    Representations.{u} (K hC) ⥤ Representations.{u} P.pairCoordinates :=
  RationalInduction.lieInductionFunctor P.k P.pairCoordinates (K hC) P.preservesBracket
    (P.compactLiePair_adjoint hC) (P.compactLiePair_inclusion hC) P.adjoint_differential

/-- A specified compact coefficient in the selected constituent detects a
nonzero parabolic Ext class of its ambient induced projective. -/
theorem exists_nonzero_parabolicExt_of_selected_compactType
    [HasExt.{u} (Representations.{u} Q.parabolicPair)] (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (T : Representations.{u} (K hC)) [FiniteDimensional ℂ T.V]
    {W X : Representations.{u} P.pairCoordinates}
    (n : ℕ) (Z : (Representations.{u} Q.leviPair)) (i : W ⟶ Q.rightCohomologicalInduction n Z)
    (hi : Function.Injective (linearMap i))
    (p : W ⟶ X) (hp : Function.Surjective (linearMap p))
    (f : T ⟶ (Rk hC).obj X) (hf : f ≠ 0) :
    ∃ c : Abelian.Ext (Q.parabolicRestriction.obj ((Res).obj
        ((ambientCompactInduction (P := P) hC).obj T))) (Q.normalizedParabolic Z) n,
      c ≠ 0 := by
  let d := RationalInduction.lieInductionAdjunction P.k P.pairCoordinates (K hC) P.preservesBracket
    (P.compactLiePair_adjoint hC) (P.compactLiePair_inclusion hC) P.adjoint_differential
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hred T
  letI : (ambientCompactInduction (P := P) hC).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms d
  letI : Projective ((ambientCompactInduction (P := P) hC).obj T) :=
    Functor.PreservesProjectiveObjects.projective_obj (F := ambientCompactInduction (P := P) hC)
      inferInstance
  let a := (d.homEquiv T X).symm f
  have ha : a ≠ 0 := by
    intro hz
    apply hf
    rw [← (d.homEquiv T X).apply_symm_apply f]
    change d.homEquiv T X a = 0
    rw [hz, d.homAddEquiv_zero]
  exact Q.exists_nonzero_parabolicExt_of_selected_quotient hB l hl h₁ n Z i hi p hp a ha

/-- A prescribed compact type of the selected irreducible yields a
nonzero parabolic Ext class in the cohomological induction degree. -/
theorem BottomLayerSubquotient.exists_nonzero_parabolicExt_of_occurs
    [HasExt.{u} (Representations.{u} Q.parabolicPair)] (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} {Z : (Representations.{u} Q.leviPair)} (S : ClassicalFPP.ABPTV.BottomLayerSubquotient Q Z X)
    (δ : CompactType A₀) (hδ : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) :
    ∃ c : Abelian.Ext (Q.parabolicRestriction.obj ((Res).obj
        ((ambientCompactInduction (P := P) hC).obj (P.compactTypePairLift hC δ))))
      (Q.normalizedParabolic Z) Q.degree, c ≠ 0 := by
  obtain ⟨g, hg⟩ := hδ
  let T := P.compactTypePairLift hC δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  let X₀ := ABPTV.inCoordinates (P := P.pairCoordinates) ρX X
  let Y := (Rk hC).obj X₀
  have hT : T.coaction = transport δ.action e :=
    P.compactRationalModule_coaction hC (transport δ.action e)
  have hY : Y.coaction = X₀.coaction :=
    inflate_coaction P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) X₀
  let F := fullCompactHomEquiv (P.compactLiePair_full hC) T Y
  let b₀ : linearIntertwiners (transport δ.action e) X₀.coaction := by
    letI := δ.action
    letI := transport δ.action e
    letI := X₀.coaction
    exact g.comp (transportHom δ.action e)
  let b := homAlongCoaction hT.symm hY.symm b₀
  let f := F.symm b
  have hf : f ≠ 0 := by
    intro hz
    letI := T.coaction
    letI := Y.coaction
    let z₀ : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) T.V Y.V := 0
    have hb : b = z₀ :=
      (F.apply_symm_apply b).symm.trans
      ((congrArg F hz).trans (map_zero F))
    apply hg
    apply LinearMap.ext
    intro v
    have hh := congrArg (fun k : linearIntertwiners T.coaction Y.coaction ↦ k.toLinearMap (e.symm v)) hb
    change g (e (e.symm v)) = 0 at hh
    exact (congrArg (fun w ↦ g w) (e.apply_symm_apply v)).symm.trans hh
  exact Q.exists_nonzero_parabolicExt_of_selected_compactType hB l hl h₁ hC hred
    T Q.degree Z S.inclusion S.injective S.quotient S.surjective f hf

end ClassicalFPP.ProperThetaStableParabolic
