import AlgebraicFPP.CentralGrading
import AlgebraicFPP.FineCoroot
import ClassicalFPP.SectionNineCharacter

/-! The angular grading and the extremal parameter in Section 9. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open ABPTV RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ} {D : SpectralData Λ a κ}

namespace Angular
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} (F : Angular P C D)

/-- When all angular entries are equal, any grading containing the
angular parabolic is constant. Hence a unit gap must already occur
inside a factor, with the appropriate scale for that factor. -/
theorem violating_of_constant (ha : ∀ i j, a i = a j)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hc : C.centralCharacter F.parameter = C.centralCharacter ξ.val.val) :
    ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
      (D.factor k).ν j.castSucc - (D.factor k).ν j.succ := by
  obtain ⟨G⟩ := F.gap ξ hout hc
  by_contra! h
  have ho := D.outer G h
  obtain ⟨i,j,hji⟩ := ho.proper
  exact hji.not_ge (ho.contains j i (ha i j).le)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))

theorem stages_of_constant (h : ∀ i j, a i = a j) :
    OuterStages ha X C F.H₀ F.parameter := by
  apply OuterStages.of_central
  intro α
  obtain ⟨i,j,_,hr⟩ := F.roots α
  change (C.rootSystem.root α F.H₀).re = 0
  rw [hr, LinearMap.sub_apply, Complex.sub_re, F.grades, F.grades, h i j, sub_self]

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {W : CompactWeightData P} (T : BottomLayerCartan W Q)

/-- For a proper angular parabolic the parameter of the fine Levi
determines both the central character and all coarser inductions. -/
theorem stages_of_lowest (G : Angular P Q.C D)
    (hg : G.H₀ = Q.grading) (ξ : Q.C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ξ.centralCharacter) :
    letI := ambientPresentation P ha
    ∀ I : ABPTV.BottomLayerInput T X,
    G.parameter = T.fineParameter I (ABPTV.theorem23 P) →
    Simple X ∧ OuterStages ha X Q.C G.H₀ G.parameter ∧
      Q.C.centralCharacter G.parameter = Q.C.centralCharacter ξ.val.val := by
  letI := ambientPresentation P ha
  intro I hp
  rw [hg,hp]
  exact ⟨(ABPTV.simple_iff_irreducible (ambientPresentation P ha) X).mpr I.irreducible,
    outerStages_of_singularization ha Q _ (T.outerStages I (ABPTV.theorem23 P)), T.fine_character_eq I (ABPTV.theorem23 P) hχ⟩

theorem violating_of_lowest (G : Angular P Q.C D) (hg : G.H₀ = Q.grading)
    (hi : GoodRangeSimple (P := P) ha) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : Q.C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ξ.centralCharacter) :
    letI := ambientPresentation P ha
    ∀ I : ABPTV.BottomLayerInput T X,
    G.parameter = T.fineParameter I (ABPTV.theorem23 P) →
    ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
      (D.factor k).ν j.castSucc - (D.factor k).ν j.succ := by
  letI := ambientPresentation P ha
  intro I hp
  obtain ⟨hs,ho,hc⟩ := G.stages_of_lowest ha X T hg ξ hχ I hp
  exact G.violating_of_outside ha X hs hi ho hno ξ hout hc

end Angular
end ClassicalFPP.SectionNine
