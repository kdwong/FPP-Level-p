import AlgebraicFPP.Symplectic.SplitCartanAssembly
import AlgebraicFPP.Symplectic.ScalarExistence
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourSelectedLines
import ClassicalFPP.SectionFourContentStagesSelectedCompatibility
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import ClassicalFPP.SectionFourTrivialQuotientExample
import Batteries.Tactic.OpenPrivate

/-! Real symplectic parameters. The last definitions are statements of
external results, in coordinates. They introduce no axioms. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open OrdinaryInduction
open scoped ComplexConjugate

namespace RealFineSupport

variable (d : RealFineSupport)

def HasLines (L : OrdinaryLines) : Prop :=
  ∃ I : Fintype L.ι, d.lines =
    (@Finset.univ _ I).val.map (fun i : L.ι ↦ (decide (i ∈ L.sign), L.x i))

def Counts (j b : ℕ) : Prop :=
  (d.lines.filter (fun z ↦ z.1 = true)).card = j ∧ d.lines.card = j + b

end RealFineSupport

/-- The compact parameters of the discrete factors and of the real lines.
Each plane contributes two opposite coordinates. -/
def splitCompactProfile {R : ℕ} (m j b : ℕ) (k : Fin R → ℕ) : Multiset ℝ :=
  Finset.univ.val.map (fun a : EnlargedCompactWeight.Coordinates R j b m ↦
    match a with
    | .inl (.inl i) => ((k i : ℝ) - 1) / 2
    | .inl (.inr i) => -(((k i : ℝ) - 1) / 2)
    | .inr (.inl _) => 0
    | .inr (.inr i) => (i.val : ℝ) + 1)

/-- The assignment of a real parameter to a Harish-Chandra module. -/
abbrev SymplecticParameterRelation :=
  ∀ n : ℕ, Representations.{0} (originalSymplecticCartanPair n).pairCoordinates → RealFineSupport → Prop

section Character

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

/-- Restriction of the real character to the actual nonzero fine
blocks. Coordinates are counted with multiplicity. -/
def HasRestoredCoordinates (d : RealFineSupport) : Prop :=
  d.blocks = if hf : signedContent μ ≠ 0 then
    let I := originalContentBottomLayerInput n μ hμ hf X δ hX hδ hw
    let Q := originalContentParabolic n μ hμ hf
    (Finset.univ.filter fun i ↦ signedContent μ i ≠ 0).val.map (fun i ↦
      (|signedContent μ i|, |((originalNativeFullWeightBasis n).repr
        ((I.selectedLevi h23).parameter + Q.rhoU) i).re|))
  else 0

/-- Restore the nilradical half-sum at the actual fine Levi. Only
nonzero content fibres enter the definition of the plane parameters. -/
def restoredFineRow : Fin n → ℝ :=
  if hf : signedContent μ ≠ 0 then
    let I := originalContentBottomLayerInput n μ hμ hf X δ hX hδ hw
    let Q := originalContentParabolic n μ hμ hf
    fun i ↦ ((originalNativeFullWeightBasis n).repr
      ((I.selectedLevi h23).parameter + Q.rhoU) i).re
  else 0

/-- A fine parameter at the chosen lowest type. Its plane coordinates
come from the signed spectrum of the selected Levi. Its real lines
are read from a normalized ordinary quotient of the central factor. -/
def RealFineAt (d : RealFineSupport) : Prop :=
  (∃ Λ : Module.Dual ℂ (originalNativeFullCartan n),
    HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ) ∧
    ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0) ∧
  d.compact = Finset.univ.val.map (signedContent μ) ∧
  d.signedBlocks = (Finset.univ.filter fun i ↦ signedContent μ i ≠ 0).val.map
    (RealFineSupport.signedPair (signedContent μ) (restoredFineRow μ hμ X δ hX hδ hw h23)) ∧
  ∃ L : OrdinaryLines,
    SelectedLines μ hμ X δ hX hδ hw h23 L (R := fun r ↦ @NormalLines r) ∧
    d.HasLines L ∧ ∀ i, 0 ≤ L.x i

/-- Intrinsic relation between a representation and its fine Cartan
parameters, allowing an isomorphic realization. -/
def HasSplitParameter : SymplecticParameterRelation :=
  fun r Y d ↦
    ∃ (V : HC.{0} (splitSymplecticPresentation r).pair),
      Nonempty (Y ≅ ABPTV.inCoordinates (splitSymplecticPresentation r) V) ∧
    ∃ (ν : Fin r → ℤ) (hν : Antitone ν)
      (τ : CompactType (compactSymplecticCoordinateAlgebra r))
      (hV : (ABPTV.inCoordinates (splitSymplecticPresentation r) V).IsIrreducible)
      (hl : (originalNativeCompactWeightData r).IsLowest
        (ABPTV.inCoordinates (splitSymplecticPresentation r) V).coaction τ)
      (ht : (originalNativeCompactWeightData r).IsHighestWeight τ
        (originalNativeCompactWeight r (fun i ↦ (ν i : ℂ))))
      (h : ABPTV.Theorem23Statement (originalSymplecticCartanPair r)),
      RealFineAt ν hν V τ hV hl ht h d

end Character

/-- Harish-Chandra parameters of the discrete series on the symplectic
factor, up to the compact Weyl group. -/
abbrev DiscreteSeriesParameter :=
  ∀ n : ℕ, Representations.{0} (originalSymplecticCartanPair n).pairCoordinates → Multiset ℝ → Prop

def holomorphicParameter (m : ℕ) : Multiset ℝ :=
  Finset.univ.val.map (fun i : Fin m ↦ (i.val : ℝ) + 1)

/-- At rank zero the only parameter is empty and its module is the trivial line. -/
def HasDiscreteParameter (Δ : DiscreteSeriesParameter) (m : ℕ)
    (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates) (ξ : Multiset ℝ) : Prop :=
  if m = 0 then ξ = 0 ∧ Nonempty (H ≅ Representations.trivialCoefficients _ (ModuleCat.of ℂ ℂ))
  else Δ m H ξ

/-- Asgari–Schmidt, §3.5, pp. 184–185, with k = m+1 > m. -/
def HolomorphicDiscreteSeriesStatement (Δ : DiscreteSeriesParameter) : Prop :=
  ∀ m, 0 < m → ∃ H : ScalarHolomorphicSeries m, Δ m H.H.obj (holomorphicParameter m)

/-- The scalar holomorphic parameter relation on the discrete-series
coefficients that occur in the deformation of Lemma 4.7. -/
def scalarDiscreteParameter : DiscreteSeriesParameter :=
  fun m Y ξ ↦ ξ = holomorphicParameter m ∧
    ∃ H : ScalarHolomorphicSeries m, Nonempty (Y ≅ H.H.obj)

theorem scalar_holomorphic_parameter :
    HolomorphicDiscreteSeriesStatement scalarDiscreteParameter := by
  intro m _
  obtain ⟨H⟩ := scalar_holomorphic_exists m
  exact ⟨H,rfl,H,⟨Iso.refl _⟩⟩

open private trivialLineHC trivialLineHC_simple trivialLineHC_unitary
  from ClassicalFPP.SectionFourTrivialQuotientExample

theorem holomorphic_series {Δ : DiscreteSeriesParameter} (h : HolomorphicDiscreteSeriesStatement Δ)
    (m : ℕ) : ∃ H : ScalarHolomorphicSeries m,
      HasDiscreteParameter Δ m H.H.obj (holomorphicParameter m) := by
  obtain _ | m := m
  · let H := trivialLineHC (originalSymplecticCartanPair 0)
    let v : H.obj.V := show ℂ from 1
    have hv : v ≠ 0 := (one_ne_zero : (1 : ℂ) ≠ 0)
    have hs (X : Matrix (Fin 0) (Fin 0) ℂ) : originalCompactMatrixAction 0 (ABPTV.inCoordinates (splitSymplecticPresentation 0) H).coaction X v =
        (((0 + 1 : ℕ) : ℂ) * X.trace) • v := by
      have hX : X = 0 := Subsingleton.elim _ _
      rw [hX, map_zero, LinearMap.zero_apply, Matrix.trace_zero, mul_zero, zero_smul]
    refine ⟨⟨H, trivialLineHC_simple _, trivialLineHC_unitary _, v, hv, hs,
      fun _ ↦ rfl⟩, ?_⟩
    rw [HasDiscreteParameter, if_pos rfl]
    exact ⟨by simp [holomorphicParameter], ⟨Iso.refl _⟩⟩
  obtain ⟨H, hH⟩ := h _ (Nat.succ_pos m)
  exact ⟨H, by rw [HasDiscreteParameter, if_neg (Nat.succ_ne_zero m)]; exact hH⟩

/-- The character τ of SR–V, Proposition 4.2, on one real-line
reflection. Take the root of each θ-pair whose coefficient on the
specified line is +1. For a distinct compact coordinate x the two
possible roots are eᵢ+e_line and −eᵢ+e_line, of grades x and −x.
Only strictly positive grades belong to the nilradical. Roots outside
this list evaluate to one. -/
def RealFineSupport.lineShift (d : RealFineSupport) : ℂ :=
  (d.compact.map fun x ↦ (if 0 < x then (-1 : ℂ) else 1) *
    (if 0 < -x then (-1 : ℂ) else 1)).prod

/-- Salamanca-Riba and Vogan, Proposition 4.2 and Theorem 4.3, in
split symplectic coordinates. The parameter relation denotes a fine
Langlands realization of the corresponding module. All three factors
of the inducing character, including the continuous parts, must agree.
The residual discrete series is arbitrary. The finite character is compared on each generating reflection. -/
def OrdinaryCorrespondenceStatement (paramRel : SymplecticParameterRelation)
    (Δ : DiscreteSeriesParameter) : Prop :=
  ∀ (n : ℕ) (Y : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates)
    (d : RealFineSupport), paramRel n Y d →
    ∀ (m R j b A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i)
      (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates),
    HasDiscreteParameter Δ m H d.single →
    ∀ (t : Lemma47SplitBlock R j b → ℂ),
    (∀ i, conj (t i) = t i) → (∀ i, 0 ≤ (t i).re) →
    d.planes = Finset.univ.val.map (fun i ↦ (((k i : ℝ) - 1) / 2, (t (.inl i)).re)) →
    d.lines.map (fun l ↦ (d.lineShift * (-1 : ℂ) ^ l.1.toNat, l.2)) =
      Finset.univ.val.map (fun i : Fin j ⊕ Fin b ↦
        ((-1 : ℂ) ^ Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) i, (t (.inr i)).re)) →
    ∀ (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
      (g : Lemma47SplitBlock R j b → ℝ) (hg : ∀ i, 0 < g i) (hi : Function.Injective g),
      (∀ i u, g i < g u → (t i).re ≤ (t u).re) →
      ComparisonData.IsPrescribedQuotient Y
        (lemma47SplitStandardModule e g hg hi A k
          (fun i ↦ lt_of_lt_of_le (by decide) (hk i)) H t)

end ClassicalFPP.SectionFour
