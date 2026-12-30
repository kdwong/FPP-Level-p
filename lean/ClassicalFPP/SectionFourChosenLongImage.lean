import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialLineOfRelativeOperators
import ClassicalFPP.PositiveIntertwinerImage

/-! Selection of the quotient by the long intertwiner. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

open SectionThree Representations

section Image

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P₀ : CartanPair A₀ g₀} [ρP₀ : P₀.pairCoordinates.Presentation] {X Y : Representations.{0} P₀.pairCoordinates}

/-- A generating vector in a copy of the specified compact type is
carried to a nonzero vector in every nonzero opposite submodule. -/
def HasGeneratingTypeImage (δ : CompactType A₀) (a : X ⟶ Y) : Prop :=
  letI := X.coaction
  letI := δ.action
  ∃ (f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) X.V) (u : Fin δ.dim → ℂ),
    X.Generates (f u) ∧ linearMap a (f u) ≠ 0 ∧ Y.InEveryNonzeroSubmodule (linearMap a (f u))

theorem HasGeneratingTypeImage.simple {δ : CompactType A₀} {a : X ⟶ Y}
    (h : HasGeneratingTypeImage δ a) :
    a ≠ 0 ∧ (intertwinerImage a).IsIrreducible ∧ δ.Occurs (intertwinerImage a).coaction := by
  let _ := X.coaction
  let _ := δ.action
  obtain ⟨f, u, hg, hne, hw⟩ := h
  have ha : a ≠ 0 := fun e ↦ hne (LinearMap.congr_fun (congrArg linearMap e) (f u))
  refine ⟨ha, irreducible_intertwinerImage_of_generator a ha (f u) hg hw,
    GeneratesAtType.occurs (X := X) (δ := δ) ⟨f, u, hg⟩ (q := intertwinerToImage a) ?_⟩
  intro e
  exact hne (congrArg Subtype.val (LinearMap.congr_fun (congrArg linearMap e) (f u)))

end Image

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedComplementaryStandardModule prescribedWallRelativeStandardModule
  prescribedWallRestrictionMap lemma47SplitInducingCoefficient OrdinaryInduction.NormalizedData.parameterFunctor
  PrescribedTwoLineLowestNormalization PrescribedEndLowestNormalization PrescribedPlaneLowestNormalization

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "J" => Lemma47SplitBlock R l b
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "Cℂ" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "ρ" c => ((pointRepresentation c).comp κ)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R l b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card
local notation "sidx" j => (Option.some (α := Fin (N + 1)) j)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3200 in
/-- When the lowest compact type generates the source and its image
belongs to every nonzero submodule of the opposite standard module, one
can take the quotient on the whole ray to be the image of the long
product. No choice of a quotient map enters the hypotheses. -/
theorem plateauTrivialLine_on_long_image
    (k : Fin R → ℕ) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)
    (δ : CompactType C) (η : Fin rank → ℤ)
    (hδ : (originalNativeCompactWeightData rank).IsHighestWeight δ (τweight η))
    (e₀ : EnlargedCompactWeight.Coordinates R l b m ≃ Fin rank)
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (a : Fin b) (ha : a ∈ S) (t : J → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + rank ≤ n)
    (hηshift : ∀ i : Fin rank, μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (s : ComplementaryWallSequence x MovingAxes)
    (href : ∀ i j : Fin rank ⊕ Fin rank,
      w (trivialLineMovingGrading MovingAxes) i < w (trivialLineMovingGrading MovingAxes) j → w x i < w x j)
    (hwalls : ∀ i : Fin N, ∃ α : ComplementaryRootSignature J,
      α.Valid (prescribedWallMovingBlocks (R := R) (j := l) S) ∧
      (∀ u z : Fin rank ⊕ Fin rank, (w (s.descendingFlag i.castSucc) u <
        w (s.descendingFlag i.castSucc) z ∧ w (s.descendingWall i) u = w (s.descendingWall i) z) ↔
        α.Crosses (prescribedWallLabel e u) (prescribedWallLabel e z)) ∧
      ∀ v ≥ (0 : ℝ), α.activeThreshold m k <
        (α.activeParameter (plateauTrivialLineParameters S t (v : ℂ))).re) :
    let hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
    let Z := lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (M : prescribedIntermediateLocalStandard e d hd he S s href Z false t 0 ⟶
      prescribedIntermediateLocalStandard e d hd he S s href Z true t 0)
      (T : ∀ v : Ray, ∀ i : Fin N,
        prescribedWallRelativeStandardModule e d hd he S s href Z i false t (v.val : ℂ) ⟶
        prescribedWallRelativeStandardModule e d hd he S s href Z i true t (v.val : ℂ)),
    (∀ (v : Ray) (i : Fin N),
      PrescribedAdjacentLowestNormalization e d hd he S s href Z i t (v.val : ℂ) k (T v i)) →
    let A := prescribedInducedProduct e d hd he S t s href Z M T
    let Y := fun v : Ray ↦ prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ)
      (sidx (Fin.last N))
    (∀ v, HasGeneratingTypeImage δ (A v)) →
    (Y zeroRay).CompactAdmissible →
    (∀ i, conj (t i) = t i) →
      PrescribedTrivialLineSignConclusion δ (fun v ↦ intertwinerImage (A v)) η μ m p hlen := by
  intro hk Z M T hn A Y hg hadm ht
  have him := fun v ↦ (hg v).simple
  exact plateauTrivialLine_of_relative_operators e d hd he S
    k hk₂ H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη a ha t
    μ hμ hp hm hlen hηshift s href hwalls (fun v ↦ intertwinerImage (A v))
    (fun v ↦ (him v).2.1) (fun v ↦ (him v).2.2)
    M T hn (fun v ↦ intertwinerToImage (A v))
    (fun v ↦ intertwinerToImage_surjective (A v)) (fun v ↦ (him v).1)
    (fun v ↦ (ker_intertwinerToImage (A v)).le)
    (fun _ τ _ ↦ compactAdmissible_intertwinerImage (A zeroRay) hadm _ τ) ht

end ClassicalFPP.SectionFour
