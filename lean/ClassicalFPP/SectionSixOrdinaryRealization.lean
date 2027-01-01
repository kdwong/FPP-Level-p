import SharedGK.Modules.Basic
import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixProposition64
import ClassicalFPP.SectionSixMovingCovector
import ClassicalFPP.SectionSixRayCharacter
import ClassicalFPP.SectionSixFrobeniusCopy
import ClassicalFPP.SectionSixHarmonicEvaluation
import ClassicalFPP.SectionSixDefiningActions

/-! The ordinary orthogonal induction in Proposition 6.4. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 580000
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
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum.Column
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  (E : R.SplitCoordinates a)
local notation "B₀" => P.cartanHermitianForm
local notation "ν₀" => R.parameterAt E R.x
local notation "ξ₀" => R.lineDirection E I
local notation "family" => ordinaryRay N Z (splitLine N S (ν₀) (ξ₀))

variable {m n ε δ : ℕ} {α : Weight m} {β : Weight n}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [PreconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {T : R.Column I}
local notation "AdK" => ((pointRepresentation P.adjoint).comp κ : Representation ℂ K 𝔤)

/-- The ordinary parabolic, its irreducible inducing representation and
the inclusion of the lowest type in the tensor of exterior columns
give the realization used in Proposition 6.4.
The real infinitesimal characters, the Cartan twists, multiplicity one,
and the adjoint evaluation are deduced from these data. -/
theorem realization_of_positions
    (hI : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ w : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A w)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (d : InducingWeight N Z S (ν₀) (ξ₀))
    (hf : FrameSymmetry N Z S (ν₀) (ξ₀))
    (J : Ray → Representations.{0} P.pairCoordinates)
    (hirr : ∀ t, (J t).IsIrreducible)
    (hadm : ∀ t, (J t).IsHarishChandra)
    (hsub : ∀ t, Representations.IsSubquotient (J t) ((family) t))
    (U : CompactType A) (ho : ∀ t, U.Occurs (J t).coaction)
    (G₀ : DefiningActions (R := R) κ D.vector P)
    (Y : InducingColumns N Z U G₀.small hP)
    (ω : Representation ℂ K W)
    (L : ∀ τ : CompactType A,
      Occurs (V := ↥(T.target κ G₀).toSubmodule) (typeAt κ τ) (T.target κ G₀).toRepresentation →
      Nonempty (R.LongOperator I G₀.large (G₀.small.comp κ) (typeAt κ τ)
        (compactAt κ ((family) o)) ω (fun t ↦ compactAt κ (J t))))
    (loc : ∀ τ : CompactType A,
      Occurs (V := ↥(T.target κ G₀).toSubmodule) (typeAt κ τ) (T.target κ G₀).toRepresentation →
      τ.Occurs (J o).coaction →
      ∃ (w : Fin (zeroLength α) → ℤ)
        (w' : Fin (retainedRank β (zeroLength α) ε δ) → ℤ),
        T.Weights (tailWeight α (SectionFive.zeroLength_le α))
          (smallRow β (zeroLength α) ε δ) ε δ w w' ∧
        SectionSeven.SpinPosition D₀ X μ (integralRows e α β)
          (signedRows e (extendRow α (SectionFive.zeroLength_le α) w)
            (extendRow β (retained_le β (zeroLength α) ε δ) w') - integralRows e α β)
          h23 (P.pairCoordinatesConjugation hP) (J o) U τ) :
    T.Realization e X μ h23 α β ε δ := by
  obtain ⟨i, _⟩ := hI.nonempty
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun x y h ↦ hsep x y fun _ ↦ h _
  obtain ⟨C, H, hs, hp, hi, ⟨Q⟩⟩ := T.compact_columns (D := D) Z κ G₀ Y hsep hc hK
  obtain ⟨C₀, hζ, F₀, he⟩ := SplitAxes.normalized_action Z κ (I := I) D G₀.vector_ne_zero hP hsep hspan hinter
  obtain ⟨G, e₀, m₀, f, hm, hcoeff⟩ := frobenius_copy N Z κ
    (splitLine N S (ν₀) (ξ₀) (o).val) U hsep hspan (S.compact_trivial _) Y.fibre C
    (Nat.zero_lt_of_lt i.isLt) (occurs_in_source κ hsep hc U (hsub o) (ho o))
    C₀.ev F₀ (C₀.E o) (he o)
  obtain ⟨ι, hι, τ, hd, hfull⟩ := finite_tensor_spectrum κ hsep hc P.adjoint U
  have hbi (k : K) (x y : 𝔤) : (B₀) ((AdK) k x) ((AdK) k y) = (B₀) x y := by
    have h := P.cartanHermitianForm_atPoint hA hP (κ k) x y
    rw [conjugation_fixes_points hP hK k] at h
    exact h
  have heval := harmonic_evaluation (V := ↥(T.target κ G₀).toSubmodule) C₀ U T
    hsep hc τ hd hfull H hs hp hi e₀ C.vector
    G m₀ hm f hcoeff (B₀) P.cartanHermitianForm_positive hbi
    D.axis (D.coefficient I) (D.nonzero G₀.vector_ne_zero) D.fixed
    (fun x ↦ (LinearMap.congr_fun hζ x).trans (D.covector_sum I x))
    G₀.realBlock (fun i _ ↦ G₀.entries i) (T.target κ G₀).toRepresentation Q
  refine .mk P (family) J κ hP h24 C₀ hsep hc hK U hirr hadm hsub ho ?_
    (FrameSymmetry.twist N Z S (ν₀) (ξ₀) hA hf) τ
    {j | Occurs (V := ↥(T.target κ G₀).toSubmodule) (typeAt κ (τ j)) (T.target κ G₀).toRepresentation}
    (conj Y.sign) G heval ω ?_ (fun j ↦ loc (τ j))
  exact fun t ↦ ⟨d.C, InducingWeight.real_character N Z κ S (ν₀) (ξ₀) hsep hc hZ hproj
    hspan d t (hsub t)⟩
  intro j hj
  obtain ⟨Aop⟩ := L (τ j) hj
  exact .mk G₀.large (G₀.small.comp κ) (T.op.degree R.odd.card) (T.target κ G₀) hj Aop


/-- The direct product case, where no common central kernel is needed. -/
theorem realization_of_ordinary
    (hI : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ w : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A w)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (d : InducingWeight N Z S (ν₀) (ξ₀))
    (hf : FrameSymmetry N Z S (ν₀) (ξ₀))
    (J : Ray → Representations.{0} P.pairCoordinates)
    (hirr : ∀ t, (J t).IsIrreducible)
    (hadm : ∀ t, (J t).IsHarishChandra)
    (hsub : ∀ t, Representations.IsSubquotient (J t) ((family) t))
    (U : CompactType A) (ho : ∀ t, U.Occurs (J t).coaction)
    (G₀ : DefiningActions (R := R) κ D.vector P)
    (Y : InducingColumns N Z U G₀.small hP)
    (ω : Representation ℂ K W)
    (L : ∀ τ : CompactType A,
      Occurs (V := ↥(T.target κ G₀).toSubmodule) (typeAt κ τ) (T.target κ G₀).toRepresentation →
      Nonempty (R.LongOperator I G₀.large (G₀.small.comp κ) (typeAt κ τ)
        (compactAt κ ((family) o)) ω (fun t ↦ compactAt κ (J t))))
    (loc : ∀ τ : CompactType A,
      Occurs (V := ↥(T.target κ G₀).toSubmodule) (typeAt κ τ) (T.target κ G₀).toRepresentation →
      τ.Occurs (J o).coaction →
      ∃ (w : Fin (zeroLength α) → ℤ)
        (w' : Fin (retainedRank β (zeroLength α) ε δ) → ℤ),
        T.Weights (tailWeight α (SectionFive.zeroLength_le α))
          (smallRow β (zeroLength α) ε δ) ε δ w w' ∧
        ResidualPosition D₀ X μ (integralRows e α β)
          (signedRows e (extendRow α (SectionFive.zeroLength_le α) w)
            (extendRow β (retained_le β (zeroLength α) ε δ) w') - integralRows e α β)
          h23 (P.pairCoordinatesConjugation hP) (J o) U τ) :
    T.Realization e X μ h23 α β ε δ := by
  refine realization_of_positions N Z κ S E hI hP h24 hsep hc hK hZ hproj hspan hinter
    D d hf J hirr hadm hsub U ho G₀ Y ω L ?_
  intro τ ht hτ
  obtain ⟨w,w',hw,h⟩ := loc τ ht hτ
  exact ⟨w,w',hw,.ordinary h⟩

#print axioms realization_of_positions
#print axioms realization_of_ordinary
end IntegralDatum.Column
end ClassicalFPP.SectionSix
