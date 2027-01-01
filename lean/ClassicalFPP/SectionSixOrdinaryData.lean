import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPositions
import ClassicalFPP.SectionSevenSpinTorus
import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixOrdinaryRealization
import ClassicalFPP.SectionSixRotationCoordinates
import ClassicalFPP.SectionSixInducingAxes
import ClassicalFPP.SectionSixTailCartan
import ClassicalFPP.SectionSixRetainedFactor

/-! The ordinary induced module of the retained orthogonal datum. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module SectionFive
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  (E : R.SplitCoordinates a)

variable {m n ε δ : ℕ} {α : Weight m} {β : Weight n}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}

/-- A family of irreducible subquotients through the given module at
the origin. The long operators act on the fixed compact picture. -/
inductive DeformedSeries (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (S : SplitData N a) (E : R.SplitCoordinates a) (D : SplitAxes N S E)
    (G : DefiningActions (R := R) κ D.vector P) (U : CompactType A)
    (J₀ : Representations.{0} P.pairCoordinates) (I : Finset (Fin R.f)) : Prop where
  | mk {W : Type} [AddCommGroup W] [Module ℂ W]
      (d : InducingWeight N Z S (R.parameterAt E R.x) (R.lineDirection E I))
      (hf : FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I))
      (J : Ray → Representations.{0} P.pairCoordinates) (init : J o = J₀)
      (hirr : ∀ t, (J t).IsIrreducible) (hadm : ∀ t, (J t).IsHarishChandra)
      (hsub : ∀ t, Representations.IsSubquotient (J t)
        (ordinaryRay N Z (splitLine N S (R.parameterAt E R.x) (R.lineDirection E I)) t))
      (ho : ∀ t, t ≠ o → U.Occurs (J t).coaction)
      (ω : Representation ℂ K W)
      (L : ∀ (T : R.Column I) (τ : CompactType A),
        Occurs (V := ↥(T.target κ G).toSubmodule) (typeAt κ τ) (T.target κ G).toRepresentation →
        Nonempty (R.LongOperator I G.large (G.small.comp κ) (typeAt κ τ)
          (compactAt κ (ordinaryRay N Z (splitLine N S
            (R.parameterAt E R.x) (R.lineDirection E I)) o)) ω (fun t ↦ compactAt κ (J t))))

/-- Each full turn in the given compact planes is the identity.
The test is independent of the sign chosen for each axis. -/
def IntegralPlanes {ι : Type} (D₀ : CompactWeightData P₀)
    (e : Basis ι ℂ (Dual ℂ D₀.h)) : Prop :=
  ∀ (b : Basis ι ℂ D₀.h) (T : SectionSeven.SpinTorus D₀ b) (i : ι),
    (∀ j, j ≠ i → e j (b i) = 0) → (e i (b i) = 1 ∨ e i (b i) = -1) →
      T.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀)

/-- The parabolic, inducing representation, compact coordinates and
selected module are fixed before a set of moving lines is chosen. -/
inductive OrdinarySeries (R : IntegralDatum)
    (e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)) (X : HC.{0} ρP₀.pair)
    (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight m) (β : Weight n) (ε δ : ℕ) : Prop where
  | positioned {A B g₀ l K a : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
      [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
      [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
      [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
      [PreconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
      [AddCommGroup a] [Module ℂ a]
      {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
      (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
      (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
      (S : SplitData N a) (E : R.SplitCoordinates a)
      (hP : P.AdjointDefinedOverReal)
      (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
      (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
      (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
      (hK : ∀ k, ∃ w : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A w)
      (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
      (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
      (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
        x ∈ N.parabolicData.parabolicPair.inclusion.range)
      (D : SplitAxes N S E)
      (G : DefiningActions (R := R) κ D.vector P)
      (Y : InducingAxes N Z G.small hP)
      (D' : CompactWeightData P)
      (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε δ)) ℂ (Dual ℂ D'.h))
      (X₁ : RationalAction κ G.large)
      (X₂ : RationalAction κ (G.small.comp κ))
      (hr : G.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
      (left : RowOrder D'.positiveElement (fun i ↦ e' (.inl i)))
      (right : RowOrder D'.positiveElement (fun i ↦ e' (.inr i)))
      (large : LargeRowAxes e' X₁ (G.small.comp κ) ε)
      (small : SmallRowAxes e' G.large X₂ δ)
      (r : D₀.h →ₗ[ℂ] D'.h)
      (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ) r)
      (J₀ : Representations.{0} P.pairCoordinates)
      (base : RetainedFactor D₀ X μ (integralRows e α β) h23 D' r
        (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
          (smallRow β (zeroLength α) ε δ)) hP J₀ ∨ IntegralPlanes D₀ e)
      (F : RetainedPositions D₀ X μ (integralRows e α β) h23 D' r
        (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
          (smallRow β (zeroLength α) ε δ)) hP J₀)
      (deform : ∀ I, R.Admissible I → ∀ U, D'.IsHighestWeight U
        (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
          (smallRow β (zeroLength α) ε δ)) → U.Occurs J₀.coaction →
          DeformedSeries N Z κ S E D G U J₀ I)

/-- A direct product description of the retained factor gives the required
positions, even without imposing occurrence on the shifted type. -/
theorem OrdinarySeries.mk
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [PreconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (S : SplitData N a) (E : R.SplitCoordinates a)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ w : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A w)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) κ D.vector P)
    (Y : InducingAxes N Z G.small hP)
    (D' : CompactWeightData P)
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε δ)) ℂ (Dual ℂ D'.h))
    (X₁ : RationalAction κ G.large)
    (X₂ : RationalAction κ (G.small.comp κ))
    (hr : G.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (left : RowOrder D'.positiveElement (fun i ↦ e' (.inl i)))
    (right : RowOrder D'.positiveElement (fun i ↦ e' (.inr i)))
    (large : LargeRowAxes e' X₁ (G.small.comp κ) ε)
    (small : SmallRowAxes e' G.large X₂ δ)
    (r : D₀.h →ₗ[ℂ] D'.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ) r)
    (J₀ : Representations.{0} P.pairCoordinates)
    (F : RetainedFactor D₀ X μ (integralRows e α β) h23 D' r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε δ)) hP J₀)
    (deform : ∀ I, R.Admissible I → ∀ U, D'.IsHighestWeight U
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε δ)) → U.Occurs J₀.coaction →
        DeformedSeries N Z κ S E D G U J₀ I) :
    R.OrdinarySeries e X μ h23 α β ε δ :=
  .positioned N Z κ S E hP h24 hsep hc hK hZ hproj hspan hinter D G Y D' e' X₁ X₂ hr
    left right large small r cartan J₀ (.inl F) F.toPositions deform

/-- The signed highest weights of the compact tensor determine their
positions in the selected module for every admissible deformation. -/
theorem OrdinarySeries.realizes (data : R.OrdinarySeries e X μ h23 α β ε δ)
    (hα : Antitone α) (hε : ε ≤ 1) (hδ : δ ≤ 1) (hlow : D₀.IsLowest (ABPTV.inCoordinates ρP₀ X).coaction μ)
    (hμ : D₀.IsHighestWeight μ (integralRows e α β))
    (shape : R.HasShape (smallRow β (zeroLength α) ε δ) (zeroLength α) ε δ)
    (hI : R.Admissible I) :
    ∃ T : R.Column I, T.Realization e X μ h23 α β ε δ := by
  cases data with
  | positioned N Z κ S E hP h24 hsep hc hK hZ hproj hspan hinter D G Y D' e' X₁ X₂ hr
      left right large small r cartan J₀ _ F deform =>
    obtain ⟨T⟩ := hI.column
    let C := coordinatesOfAxes X₁ X₂ left right large small G.orthogonal hsep hε hδ
      (Nat.zero_lt_of_lt T.i.isLt)
    obtain ⟨U, h₀, ⟨columns⟩⟩ := InducingAxes.lowest N Z κ Y X₂ hr G.orthogonal hsep hc
      right small (Nat.zero_lt_of_lt T.i.isLt) shape
    have hU : D'.IsHighestWeight U (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε δ)) := by
      rw [tailWeight, SectionFive.zero_tailWeight hα]
      exact h₀
    obtain ⟨hu, positions⟩ := F hlow hμ hU
      (.mk κ hsep hc (conjugation_fixes_points hP hK)) (by
        intro x y h
        apply hsep x y
        intro k
        obtain ⟨w, hw⟩ := hK k
        change (κ k).ofConv x = (κ k).ofConv y
        rw [hw]
        exact h w)
    obtain ⟨d, hf, J, init, hirr, hadm, hsub, ho, ω, L⟩ := deform I hI U hU hu
    subst J₀
    have occ (t : Ray) : U.Occurs (J t).coaction := by
      by_cases ht : t = o
      · subst t; exact hu
      exact ho t ht
    refine ⟨T, Column.realization_of_positions N Z κ S E hI hP h24 hsep hc hK hZ hproj
      hspan hinter D d hf J hirr hadm hsub U occ G columns ω (L T) ?_⟩
    intro τ hτ hocc
    obtain ⟨w, w', hw, ht⟩ := T.highest_weights (τ := τ) C hα shape hε hδ hsep hc
      (T.target κ G) rfl hτ
    refine ⟨w, w', hw, ?_⟩
    rw [← cartan.difference]
    exact positions τ _ ht hocc

#print axioms OrdinarySeries.mk
#print axioms OrdinarySeries.realizes
end IntegralDatum
end ClassicalFPP.SectionSix
