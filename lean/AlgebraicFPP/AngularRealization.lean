import SharedGK.Modules.Basic
import AlgebraicFPP.AngularStages

/-! The common angular parameter for the connected groups of type A. -/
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
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

namespace Angular

/-- The angular lists are read on the original module when the angular
grading is central. Otherwise they are read from the inducing module
attached to the prescribed lowest type by Theorem 2.3. -/
inductive Realized (W : CompactWeightData P)
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha)) :
    {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} → Angular P C D → Prop where
  | central {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {F : Angular P C D}
      (flat : ∀ i j, a i = a j)
      (character : HasInfinitesimalCharacter X.obj.lieAction (C.centralCharacter F.parameter)) :
      Realized W ha X F
  | proper {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
      (T : BottomLayerCartan W Q) {F : Angular P Q.C D}
      (grading : F.H₀ = Q.grading)
      (parameter : letI := ambientPresentation P ha
        ∃ I : ABPTV.BottomLayerInput T X, F.parameter = T.fineParameter I (ABPTV.theorem23 P)) :
      Realized W ha X F

variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {F : Angular P C D}
  {W : CompactWeightData P} {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)}
  {X : HC.{0} (ambient P ha)}

/-- A single fine parameter supplies the infinitesimal character and
the induction in stages for every coarser angular grading. -/
theorem Realized.stages (h : Realized W ha X F) (hX : Simple X)
    (ξ : C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ξ.centralCharacter) :
    OuterStages ha X C F.H₀ F.parameter ∧
      C.centralCharacter F.parameter = C.centralCharacter ξ.val.val := by
  cases h with
  | central flat hF =>
    refine ⟨F.stages_of_constant ha X flat, ?_⟩
    letI := ambientPresentation P ha
    letI : Nontrivial X.obj.V := ((simple_iff_irreducible (ambientPresentation P ha) X).mp hX).1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
    apply AlgHom.ext
    intro z
    apply smul_left_injective ℂ hv
    exact (hF z v).symm.trans (hχ z v)
  | proper T hg hp =>
    letI := ambientPresentation P ha
    obtain ⟨I,he⟩ := hp
    exact (stages_of_lowest ha X T _ hg ξ hχ I he).2

end Angular
end ClassicalFPP.SectionNine
