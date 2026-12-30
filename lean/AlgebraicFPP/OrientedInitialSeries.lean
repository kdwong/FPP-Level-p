import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedAxisReflection
import AlgebraicFPP.OrientedSimpleFactor
import AlgebraicFPP.OrientedWeightFamily
import AlgebraicFPP.OrientedRetainedSeries

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

open SectionFour SectionFive

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : ABPTV.CompactRealization A)

variable {m n ε δ : ℕ} {α : Weight m} {β : Weight n}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}

/-- Real infinitesimal character of the original constituent and a single
extremal functional suffice for all simultaneous motions of the real lines.
The compact correction is prescribed on the initial inducing data. -/
theorem ordinarySeries_of_initial_functional [PreconnectedSpace K.K]
    (hα : Antitone α)
    (shape : R.HasShape (smallRow β (zeroLength α) ε δ) (zeroLength α) ε δ)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (Y : InducingAxes N Z G.small hP)
    (D' : CompactWeightData P)
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε δ)) ℂ (Dual ℂ D'.h))
    (X₁ : RationalAction K.complexPoints G.large)
    (X₂ : RationalAction K.complexPoints (G.small.comp K.complexPoints))
    (hr : G.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (left : RowOrder D'.positiveElement (fun i ↦ e' (.inl i)))
    (right : RowOrder D'.positiveElement (fun i ↦ e' (.inr i)))
    (large : LargeRowAxes e' X₁ (G.small.comp K.complexPoints) ε)
    (small : SmallRowAxes e' G.large X₂ δ)
    (r : D₀.h →ₗ[ℂ] D'.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ) r)
    (J₀ : Representations.{0} P.pairCoordinates)
    (F : RetainedFactor D₀ X μ (integralRows e α β) h23 D' r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε δ)) hP J₀)
    (hn : D'.HasKillingNorm)
    (hs : CategoryTheory.Simple X)
    (h₀ : Representations.IsSubquotient J₀
      ((N.parameterFunctor (S.character (R.parameterAt E R.x)) P.preservesBracket).obj Z))
    (C : PositiveCartan (ℂ ⊗[ℝ] g₀)) (hh : C.h ≤ N.parabolicData.parabolic)
    (hnil : positiveRootSubalgebra C.h C.positiveElement ≤ N.parabolicData.parabolic)
    (ht : ∀ i, D.vector i ∈ C.h)
    (η : Module.Dual ℂ C.h) (f : Module.Dual ℂ Z.V) (hf : f ≠ 0)
    (he : ∀ x : C.h, ∀ v,
      f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hh x)) v) = η x * f v)
    (hz : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hnil x)) v) = 0)
    (hχ : C.HasRealInfinitesimalCharacter J₀.action)
    (hi : Function.Injective D.incl)
    (hp : ∀ y, D.incl y ∈ P.p)
    (hreal : ∀ y, complexificationConjugation g₀ (D.incl y) ∈ LinearMap.range D.incl)
    (hin : (R.c + R.d) % 2 = 0 ∨ R.c % 2 = 0 →
      ∃ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ),
        ∀ x, atPoint k.ofConv P.adjoint x = complexificationLieEquiv P.theta x)
    (hout : (R.c + R.d) % 2 = 1 ∧ R.c % 2 = 1 →
      ∀ b : R.LargeAxis, (∀ j, b ≠ .inl (R.plusAxis j) ∧ b ≠ .inl (R.minusAxis j)) →
      (∀ i, b = .inl (R.realAxis i) → R.x i = 0) →
      ∃ (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
        (j : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
        (u : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ)) (T : Z.V ≃ₗ[ℂ] Z.V),
        (∀ x, atPoint k.ofConv P.adjoint ((complexificationLieEquiv P.theta) x.val) = (j x).val) ∧
        (∀ q, k * WithConv.toConv (q.comp N.parabolicData.compact.coordinate.toAlgHom) =
          WithConv.toConv ((u q).comp N.parabolicData.compact.coordinate.toAlgHom) * k) ∧
        (∀ x z, T (Z.action (N.parabolicData.projection (j x)) z) =
          Z.action (N.parabolicData.projection x) (T z)) ∧
        (∀ q z, T (atPoint (u q) Z.coaction z) = atPoint q Z.coaction (T z)) ∧
        (∀ x, N.parabolicData.projection (j x) = 0 ↔ N.parabolicData.projection x = 0) ∧
        ∀ i, atPoint k.ofConv P.adjoint (D.incl (E.symm (Pi.single i 1))) =
          - ((Sum.elim (fun r ↦ if b = Sum.inl (R.realAxis r) then (-1 : ℂ) else 1)
            (fun _ ↦ (1 : ℂ)) i) • D.incl (E.symm (Pi.single i 1))))
    (hL : ∀ I, R.Admissible I → ∀ U, D'.IsHighestWeight U
      (integralRows e' 0 (smallRow β (zeroLength α) ε δ)) →
        U.Occurs J₀.coaction → HasLongProduct N Z S E K I D G U) :
    R.OrdinarySeries e X μ h23 α β ε δ := by
  have hsJ := F.irreducible hs
  obtain ⟨hw⟩ := weights_of_initial_functional N Z S E K D G hZ hproj hspan C hh hnil ht η f hf he hz hsJ hχ h₀
  exact ordinarySeries_of_long N Z S E K hα shape hP h24 hZ hproj hspan hinter D G Y D' e' X₁ X₂ hr
    left right large small r cartan J₀ F hn hsJ h₀ (fun I _ ↦ hw I)
    (fun I hI ↦ symmetry_of_initial_axes N Z S E K D hi hp hreal hin hout hI) hL

end IntegralDatum
end ClassicalFPP.SectionSix
