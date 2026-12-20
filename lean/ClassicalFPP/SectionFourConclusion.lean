import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import ClassicalFPP.SectionFourPairFormScaling
import ClassicalFPP.RealPointHermitianPairForm
import ClassicalFPP.HarishChandraForms
import ClassicalFPP.SectionThreeDeformation
import ClassicalFPP.SectionFourTrivialLineDeformation
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourOrdinaryFactorExponents
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourCentralDualCompactTypes
import ClassicalFPP.SectionFourCentralCutPositive
import ClassicalFPP.SectionFourAdaptedLeviForm
import ClassicalFPP.SectionFourZeroGradeTransport
import ClassicalFPP.SectionFourNativeGap
import ClassicalFPP.SectionFourProposition43Theorem

/-! The conclusion of Section 4 for the split real symplectic group.
The choice in Proposition 4.5 precedes the sign test. The comparison of
the zero-content exponents and the inducing data for Proposition 4.10
are explicit hypotheses of `sectionFourConclusion`. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section
open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry RationalComodule
open scoped CategoryTheory.MonObj

variable {n : ℕ}
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n

local notation "G" => Spec (CommRingCat.of A)
local notation "K" => points ℝ G ℝ
local notation "ε" => CompactRealPoints.pointHom A
local notation "φ" => (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm

private local instance : TopologicalSpace K := realPointsTopology G
private local instance : T2Space K := realPoints_t2Space G
private local instance : IsTopologicalGroup K := realPoints_isTopologicalGroup («G» := G)
private local instance : CompactSpace K := compactSpace_originalCompactRealPoints n
private local instance : MeasurableSpace K := borel K
private local instance : BorelSpace K := ⟨rfl⟩

private theorem separates : SeparatingPointFamily (fun k ↦ (ε k).ofConv) := by
  intro a b h
  apply compactOriginalRealPoints_separating n
  intro k
  have hk := h ((φ).symm (WithConv.toConv k))
  change complexPoint A (φ ((φ).symm (WithConv.toConv k))).ofConv a =
    complexPoint A (φ ((φ).symm (WithConv.toConv k))).ofConv b at hk
  simpa only [MulEquiv.apply_symm_apply] using hk

variable {V : Type} [AddCommGroup V] [Module ℂ V] {X : HCModule (originalSymplecticCartanPair n) V}

/-- Hypothesis 2.2 after changing the real scalar of the original form. -/
theorem original_positive_of_not_indefinite (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (hn : ¬ IndefiniteOn H.toForm (X.firstNoncompactLevel D)) :
    ∃ F : X.InvariantHermitianForm, F.Nondegenerate ∧ F.PositiveOnFirstNoncompactLevel D := by
  let := Module.restrictScalars ℝ ℂ V
  let := IsScalarTower.restrictScalars ℝ ℂ V
  obtain ⟨a, ha, hp⟩ := H.firstNoncompactLevel_positive_after_rescaling ε separates
    (fun k ↦ (φ k).ofConv) (fun _ ↦ rfl) (CompactRealPoints.continuous_evaluation A) hH D hn
  let b := H.toPairForm X (originalSymplecticCartanPair_real n)
    (compactOriginalRealPoints_separating n)
  exact ⟨HCModule.InvariantHermitianForm.ofPairForm X (originalSymplecticCartanPair_real n)
    (pairFormRealScale b a), pairFormRealScale_nondegenerate b ha hH, hp⟩

/-- Opposite signs on an actual lowest type and a neighbour for any
invariant form give both signs for the given nondegenerate form. -/
theorem original_first_level_of_pair_signs (hX : X.IsIrreducible)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    {δ : CompactType A} {τ : CompactType A} (hδ : (D).IsLowest X.compactAction δ) (hτ : (D).IsNeighbor δ τ)
    (F : X.toPairModule.InvariantHermitianForm (originalSymplecticPairConjugation n))
    (u : δ.isotypic X.compactAction) (v : τ.isotypic X.compactAction)
    (hu : 0 < (F.toForm u u).re) (hv : (F.toForm v v).re < 0) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  let b := HCModule.InvariantHermitianForm.ofPairForm X (originalSymplecticCartanPair_real n) F
  have hb : b.toForm ≠ 0 := fun h ↦ by
    change 0 < (b.toForm u u).re at hu
    simp [h] at hu
  have hne : H.toForm ≠ 0 := by
    let _ : Nontrivial V := hX.1
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    exact fun h ↦ hw (hH.1 w (by simp [h]))
  obtain ⟨a, ha, he⟩ := b.exists_nonzero_real_scalar ε separates (fun k ↦ (φ k).ofConv)
    (fun _ ↦ rfl) H (CompactRealPoints.continuous_evaluation A) hX hb hne
  refine SectionThree.indefiniteOn_of_scaled_witnesses b.toForm H.toForm LinearMap.id _ a ha
    u v (X.isotypic_le_firstNoncompactLevel D hδ (.inl rfl) u.property)
    (X.isotypic_le_firstNoncompactLevel D hδ (.inr hτ) v.property) hu hv ?_ ?_ <;>
    simp [he, Complex.mul_re]

end

section
open Representation TauCeti.Comodule RationalComodule
open scoped ComplexConjugate

/-- The indices, nonnegative exponents and sign set of an ordinary datum. -/
structure OrdinaryLines where
  ι : Type
  x : ι → ℝ
  sign : Finset ι

def OrdinaryLines.SignMoves (L : OrdinaryLines) (h : ℝ) : Prop := ∃ i ∈ L.sign, h ≤ L.x i

variable {n r m p : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "D" => originalNativeCompactWeightData (Nat.succ n)
local notation "G" => originalSymplecticCartanPair (Nat.succ n)
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "C[" r "]" => compactSymplecticCoordinateAlgebra (Nat.succ r)
local notation "P[" r "]" => originalSymplecticCartanPair (Nat.succ r)

/-- The enlargement is either the whole module or the specified factor of
the selected Levi. In the latter case the bottom-layer weights are compared
before the detecting constituent has been chosen. -/
inductive PlateauPlacement (X : HCModule G V) (μ : Fin (Nat.succ n) → ℤ) :
    ∀ {r p : ℕ}, CompactType C[r] → (Fin (Nat.succ r) → ℤ) →
      (Ray → PairModule (P[r]).algebraicPair) →
      (positiveIndices μ).card - p + (Nat.succ r) ≤ Nat.succ n → Prop
  | whole {p : ℕ} {δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ n))}
      {Q : Ray → PairModule (G).algebraicPair}
      {hlen : (positiveIndices μ).card - p + (Nat.succ n) ≤ Nat.succ n}
      (eq : Q zeroRay = X.toPairModule) (lowest : (D).IsLowest X.compactAction δ) :
      PlateauPlacement X μ δ μ Q hlen
  | proper {r p : ℕ} {δ : CompactType C[r]} {η : Fin (Nat.succ r) → ℤ}
    {Q : Ray → PairModule (P[r]).algebraicPair} {hlen : (positiveIndices μ).card - p + (Nat.succ r) ≤ Nat.succ n}
    {B A₂ g₂ K₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂] [Group K₂]
    {P₂ : AlgebraicPair (ℂ ⊗[ℝ] A₂) g₂} {γ₂ : PairConjugation P₂}
    {q₀ : ProperThetaStableParabolic G B} {C₀ : BottomLayerCartan D q₀}
    (I₀ : BottomLayerInput C₀ X) (h23 : Theorem23Statement G)
    (hμ : I₀.weight = originalNativeCompactWeight (Nat.succ n) (fun i ↦ (μ i : ℂ)))
    (W : PairModule P₂) (hW : W.IsIrreducible)
    (L : SectionThree.LeviProductPresentation (q₀.leviPairConjugation C₀.realAdjoint)
      (originalSymplecticPairConjugation (Nat.succ r)) γ₂ (I₀.selectedLevi h23).inducing (Q zeroRay) W)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (hss₂ : Representation.IsSemisimpleRepresentation ((pointRepresentation W.coaction).comp ε₂))
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (b₂ : (Fin σ.dim → ℂ) →ₗ⋆[ℂ] (Fin σ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hs₂ : b₂.IsSymm) (hp₂ : ∀ v, v ≠ 0 → 0 < (b₂ v v).re)
    (hi₂ : ∀ k v vector, b₂ (atPoint (ε₂ k).ofConv σ.action v)
      (atPoint (ε₂ k).ofConv σ.action vector) = b₂ v vector)
    (δP : CompactType (C[r] ⊗[ℝ] A₂)) (hδP : IsRationalProductCompactType δ σ δP)
    (lo : letI := (I₀.selectedLevi h23).lowestType.action
      letI := (SectionThree.productLeviCompactType L.coordinates δP).action
      Hom ℂ B (Fin (I₀.selectedLevi h23).lowestType.dim → ℂ)
        (Fin (SectionThree.productLeviCompactType L.coordinates δP).dim → ℂ))
    (hlo : letI := (I₀.selectedLevi h23).lowestType.action
      letI := (SectionThree.productLeviCompactType L.coordinates δP).action
      Function.Surjective lo)
    (hweight : ∀ (γ : CompactType C[r]) (τ : Fin (Nat.succ r) → ℤ) (ν : Fin (Nat.succ n) → ℤ),
      (originalNativeCompactWeightData (Nat.succ r)).IsHighestWeight γ (originalNativeCompactWeight (Nat.succ r) (fun i ↦ (τ i : ℂ))) →
      IsHorizontalTwoStrip μ ν →
      (∀ i : Fin (Nat.succ r), ν ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ = τ i - η i) →
      (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + (Nat.succ r) ≤ i.val →
        ν i = μ i) →
      ∀ γP : CompactType (C[r] ⊗[ℝ] A₂), IsRationalProductCompactType γ σ γP →
        C₀.IsLeviHighestWeight (SectionThree.productLeviCompactType L.coordinates γP)
          ((I₀.selectedLevi h23).lowestWeight +
            Sub.sub (α := C₀.Weight)
              (originalNativeCompactWeight (Nat.succ n) (fun i ↦ (ν i : ℂ))) I₀.weight)) :
    PlateauPlacement X μ δ η Q hlen

theorem PlateauPlacement.indefinite
    {X : HCModule G V} {μ : Fin (Nat.succ n) → ℤ} {δ : CompactType C[r]} {η : Fin (Nat.succ r) → ℤ}
    {Q : Ray → PairModule (P[r]).algebraicPair} {hlen : (positiveIndices μ).card - p + (Nat.succ r) ≤ Nat.succ n}
    (place : PlateauPlacement X μ δ η Q hlen) (hX : X.IsIrreducible)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (hδ : (originalNativeCompactWeightData (Nat.succ r)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ r) (fun i ↦ (η i : ℂ))))
    (hQ : (Q zeroRay).IsIrreducible) (hfin : HasFiniteMultiplicities (Q zeroRay).coaction)
    (ho : δ.Occurs (Q zeroRay).coaction)
    (hres : PrescribedTrivialLineSignConclusion δ Q η μ m p hlen) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  cases place with
  | whole eq lowest =>
    unfold PrescribedTrivialLineSignConclusion at hres
    rw [eq] at hres
    obtain ⟨γ, τ, _, F, _, hγ, _, _, strip, _, _, _, u, v, hu, hv⟩ := hres
    exact original_first_level_of_pair_signs hX H hH lowest
      (original_horizontalTwoStrip_neighbor _ γ strip hδ hγ) F u v hu hv
  | proper I h23 hμ W hW L ε hε hr hss σ hσ b₂ hs hp hi δP hδP lo hlo hw =>
    obtain ⟨F, hF⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H, hH⟩
    exact proposition410_trivialLine_first_level I h23 H hH F hF μ hμ δ η hlen Q hQ hfin ho
      W hW L ε hε hr hss σ hσ b₂ hs hp hi δP hδP lo hlo hw hres

local notation "w[" r "]" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin (Nat.succ r))

/-- The inducing data, normalized operators and bottom-layer identifications
of Proposition 4.10. The moving set is specified by its threshold. -/
inductive PlateauInduction : HCModule G V → (Fin (Nat.succ n) → ℤ) → OrdinaryLines → ℝ → ℝ → Prop
  | mk {X : HCModule G V} {μ : Fin (Nat.succ n) → ℤ} {lines : OrdinaryLines} {ℓ h : ℝ}
    {p r m R l b : ℕ} (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (Nat.succ r))
    (k : Fin R → ℕ) (hk₂ : ∀ i, 2 ≤ k i)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (H : HCModule (originalSymplecticCartanPair m) W) (hH : H.IsIrreducible)
    (hHpos : H.IsUnitarizable)
    (uH : W) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m H.compactAction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)
    (δ : CompactType C[r]) (η : Fin (Nat.succ r) → ℤ)
    (hδ : (originalNativeCompactWeightData (Nat.succ r)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ r) (fun i ↦ (η i : ℂ))))
    (e₀ : EnlargedCompactWeight.Coordinates R l b m ≃ Fin (Nat.succ r))
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (t : Lemma47SplitBlock R l b → ℂ) (S : Finset (Fin b))
    (axis : Fin l ⊕ Fin b ≃ lines.ι)
    (sign : ∀ i, axis i ∈ lines.sign ↔ Sum.isLeft i)
    (values : ∀ i, (t (.inr i)).re = lines.x (axis i))
    (cut : ∀ i, i ∈ S ↔ h ≤ (t (.inr (.inr i))).re)
    (bounds : ∀ i, 0 ≤ lines.x i ∧ (lines.x i ≤ ℓ ∨ h ≤ lines.x i))
    (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + (Nat.succ r) ≤ Nat.succ n)
    (hηshift : ∀ i : Fin (Nat.succ r), μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (hmℓ : (m : ℝ) ≤ ℓ)
    (hplane : ∀ i, |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ)
    (ht : ∀ i, conj (t i) = t i)
    (Q : Ray → PairModule (P[r]).algebraicPair)
    (hQ : ∀ v, (Q v).IsIrreducible)
    (hlowest : ∀ v, δ.Occurs (Q v).coaction)
    (hfin : HasFiniteMultiplicities (Q zeroRay).coaction)
    (hKS : ∀ (d : Lemma47SplitBlock R l b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
      (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) (S.map (plateauTrivialLineAxis e)))
      (href : ∀ i j : Fin (Nat.succ r) ⊕ Fin (Nat.succ r),
        w[r] (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) i <
          w[r] (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) j →
          w[r] (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) i <
            w[r] (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) j),
      let hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
      Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href
        (lemma47SplitInducingCoefficient e d hd he (m + 1) k hk H.toPairModule) δ Q))
    (place : PlateauPlacement X μ δ η Q hlen) :
    PlateauInduction X μ lines ℓ h
  | reflected {X : HCModule G V} {μ : Fin (Nat.succ n) → ℤ} {lines : OrdinaryLines} {ℓ h : ℝ}
    (Y : HCModule G V) (hY : Y.IsIrreducible)
    (forms : ∀ H : X.InvariantHermitianForm, ∃ F : Y.InvariantHermitianForm, F.toForm = H.toForm)
    (level : Y.firstNoncompactLevel D ≤ X.firstNoncompactLevel D)
    (data : PlateauInduction Y (dualWeight μ) lines ℓ h) :
    PlateauInduction X μ lines ℓ h

theorem PlateauInduction.indefinite
    {X : HCModule G V} {μ : Fin (Nat.succ n) → ℤ} {lines : OrdinaryLines} {ℓ h : ℝ}
    (data : PlateauInduction X μ lines ℓ h) (hX : X.IsIrreducible)
    (H₀ : X.InvariantHermitianForm) (h₀ : H₀.Nondegenerate)
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (htv : ¬ lines.SignMoves h) (hmov : ∃ i, h ≤ lines.x i) :
    IndefiniteOn H₀.toForm (X.firstNoncompactLevel D) := by
  induction data with
  | @reflected X μ lines ℓ h Y hY forms level _ ih =>
    obtain ⟨F, he⟩ := forms H₀
    obtain ⟨u, hu, v, hv, hp, hn⟩ := ih hY F (by change F.toForm.Nondegenerate; rw [he]; exact h₀) hℓ hgap htv hmov
    exact ⟨u, level hu, v, level hv, he ▸ hp, he ▸ hn⟩
  | @mk X μ lines ℓ h p r m R l b e k hk W _ _ H hH hu u hne hs hl δ η hδ e₀ hη t S axis sign values cut bounds hμ hp hm hlen
      shift hmℓ hplane ht Q hQ ho hf hKS place =>
    have low (i) (hi : lines.x i < h) : |(lines.x i)| ≤ ℓ := by
      rw [abs_of_nonneg (bounds i).1]
      exact (bounds i).2.resolve_right (not_le.mpr hi)
    have signLow (i) : |(t (.inr (.inl i))).re| ≤ ℓ := by
      rw [values]
      exact low _ (lt_of_not_ge fun ge ↦ htv ⟨axis (.inl i), (sign (.inl i)).mpr rfl, ge⟩)
    have fixed (i) (hi : i ∉ S) : |(t (.inr (.inr i))).re| ≤ ℓ := by
      rw [values]
      exact low _ (lt_of_not_ge fun ge ↦ hi ((cut i).mpr (by rwa [values])))
    obtain ⟨i, hi⟩ := hmov
    obtain ⟨j, rfl⟩ := axis.surjective i
    rcases j with i | a
    · exact (htv ⟨axis (.inl i), (sign (.inl i)).mpr rfl, hi⟩).elim
    have ha := (cut a).mpr (by rwa [values])
    exact place.indefinite hX H₀ h₀ hδ (hQ _) hf (ho _)
      (proposition410_trivialLine_algebraic e k hk H hH hu u hne hs hl δ η hδ e₀ hη S a ha t
        μ hμ hp hm hlen shift ℓ h hℓ hgap hmℓ (fun i ↦ (cut i).mp) hplane signLow fixed
        ht Q hQ ho hf hKS)

end

section
/-- The ordinary realization in the two cases of `CentralMovingSignChoice`,
with its exponents and sign subset retained. -/
def NormalLines {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y : HCModule (originalSymplecticCartanPair r) W)
    (η : Fin r → ℤ) (hη : Antitone η) (L : OrdinaryLines) : Prop :=
  ∃ (s j b : ℕ) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1),
  if hp : 0 < s then
    let hs : 2 * s ≤ r := by omega
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
      (Z : PairModule.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      J.IsDominant ν ∧ S.card = j ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.toPairModule (J.data.ordinaryFrom Z ν) ∧
      L = ⟨centralOrdinaryLineIndices (n := r) s, fun i ↦ centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val, S⟩
  else
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y.toPairModule
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν) ∧
      L = ⟨Fin r, fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re, S.val⟩

def OrientedLines {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y : HCModule (originalSymplecticCartanPair r) W)
    (η : Fin r → ℤ) (hη : Antitone η) (L : OrdinaryLines) : Prop :=
  NormalLines Y η hη L ∨
    NormalLines (centralDualHCModule r Y) (dualWeight η) (dualWeight_antitone η hη) L

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Ordinary data of the original module if the central interval is
everything, and of its selected central tensor factor otherwise. -/
def SelectedLines (μ : Fin n → ℤ) (hμ : Antitone μ) (X : HCModule P V)
    (δ : CompactType A) (hX : X.IsIrreducible)
    (hδ : (D).IsLowest X.compactAction δ)
    (hw : (D).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : Theorem23Statement P) (L : OrdinaryLines) : Prop :=
  let c := centralContentValue ∘ signedContent μ
  if hc : c ≠ 0 then
    let I := centralContentBottomLayerInput n μ hμ hc X δ hX hδ hw
    let Q := centralContentParabolic n μ hμ hc
    let C := centralContentBottomLayerCartan n μ hμ hc
    let d := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
    ∃ S : LeviTensorFactors c (zeroContentProductAxes c)
        (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
        (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing,
      OrientedLines (zeroGradeHCModule d (zeroContentProductAxes_zero_grading c)
        S.W S.W_harishChandra) (centralContentFactorWeight μ) (centralContentFactorWeight_antitone μ hμ) L
  else OrientedLines X μ hμ L

end

section
variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "B" => originalNativeFullWeightBasis n
variable {V : Type} [AddCommGroup V] [Module ℂ V]

open OrdinaryInduction

/-- The normalized ordinary line exponents have the absolute spectrum of
the zero-content principal series containing the selected factor. -/
def MatchesPrincipalLines {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y : HCModule (originalSymplecticCartanPair r) W)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (L : OrdinaryLines) : Prop :=
  ∀ (γ : PairModule.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ)),
    IsFineAt γ 0 → Module.finrank ℂ γ.V = 1 → (originalZeroFinePrincipalData r).FineOccurs γ δ →
    SectionThree.IsPairSubquotient Y.toPairModule ((originalZeroFinePrincipalData r).principal γ ν) →
    (∀ i, (ZeroFinePrincipalData.splitCoordinate ν i).im = 0) →
    ∀ i, |(ZeroFinePrincipalData.splitCoordinate ν i).re| ∈ Set.range L.x

private theorem MatchesPrincipalLines.moves {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {Y : HCModule (originalSymplecticCartanPair r) W}
    {δ : CompactType (compactSymplecticCoordinateAlgebra r)} {L : OrdinaryLines} {h : ℝ}
    (e : MatchesPrincipalLines Y δ L) (hh : HasActualZeroPrincipalExponentAtLeast r Y δ h) :
    ∃ i, h ≤ L.x i := by
  obtain ⟨γ, ν, i, hγ, hd, ho, hq, hr, hi⟩ := hh
  obtain ⟨k, hk⟩ := e γ ν hγ hd ho hq hr i
  exact ⟨k, by rwa [hk]⟩

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HCModule (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : X.IsIrreducible) (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ
      (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (h23 : Theorem23Statement (originalSymplecticCartanPair (Nat.succ m)))

/-- Agreement of the ordinary line data with the selected zero-content
factor, including the case where that factor is the original module. -/
def MatchesZeroBlock (L : OrdinaryLines) : Prop :=
  let c := signedContent μ
  let d := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
  (c = 0 → MatchesPrincipalLines X δ L) ∧
  ∀ (hc : c ≠ 0) (S : OriginalContentSelectedZeroFactors n μ hμ hc
      (originalContentBottomLayerCartan n μ hμ hc) X
      (originalContentBottomLayerInput n μ hμ hc X δ hX hδ hw) h23) δ₀,
    let Y := zeroGradeHCModule d (zeroContentProductAxes_zero_grading c) S.W S.W_harishChandra
    let r := (contentLevelIndexSet c 0).card
    (originalNativeCompactWeightData r).IsLowest Y.compactAction δ₀ →
    (originalNativeCompactWeightData r).IsHighestWeight δ₀
      (originalNativeCompactWeight r (fun i ↦ (zeroContentFibreWeight μ i : ℂ))) →
    MatchesPrincipalLines Y δ₀ L

/-- The last paragraph of Section 4. The enlargement is required only
for the chosen quotient with all its moving lines trivial. -/
theorem sectionFourConclusion
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (Λ : (originalLowestPositiveCartan n μ hμ).DominantRealParameter)
    (hχ : X.HasInfinitesimalCharacter Λ.centralCharacter)
    (hno : ¬ X.HasProperWeaklyGoodRangeRealization) (hout : Λ.OutsideFPP)
    (hpacket : Theorem23PacketStagesStatement P)
    (hirr : ∀ (R : Type) [CommRing R] [HopfAlgebra ℂ R] (q : ProperThetaStableParabolic P R),
      SectionThree.GoodRangeInductionIrreducibilityStatement q)
    (h41 : ∀ r, (originalZeroFinePrincipalData r).Proposition41cStatement)
    (hU : ∀ (f : Fin n → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)
    (h45 : ∀ (F : X.InvariantHermitianForm), F.Nondegenerate → F.PositiveOnFirstNoncompactLevel D →
      ∀ ⦃ℓ h : ℝ⦄, AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ.val.val i).re|) ℓ h →
      ∃ L, SelectedLines μ hμ X δ hX hδ hw h23 L ∧
        (L.SignMoves h → IndefiniteOn F.toForm (X.firstNoncompactLevel D)))
    (htrivial : ∀ (F : X.InvariantHermitianForm), F.Nondegenerate → F.PositiveOnFirstNoncompactLevel D →
      ∀ ⦃ℓ h : ℝ⦄, AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ.val.val i).re|) ℓ h →
      Proposition43Conclusion n μ hμ X δ hX hδ hw h23 ℓ h →
      ∀ L, SelectedLines μ hμ X δ hX hδ hw h23 L → ¬ L.SignMoves h →
        MatchesZeroBlock μ hμ X δ hX hδ hw h23 L ∧ ((∃ i, h ≤ L.x i) → PlateauInduction X μ L ℓ h)) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  obtain ⟨hr, ℓ, h, gap⟩ := native_absolute_gap (originalLowestPositiveCartan n μ hμ) B
    (originalNativeFull_rootSystem_range n) 0 Λ hout
  obtain ⟨i, hi⟩ := gap.upper_mem
  by_contra hn
  obtain ⟨F, hF, hp⟩ := original_positive_of_not_indefinite H hH hn
  have h43 := original_proposition43 n μ hμ X δ hX hδ hw h23 hpacket hirr h41
    (fun hc ↦ proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hw h23 hc
      hU Λ.val.val hχ hr) F hF hp hno Λ.val.val hχ hr gap.nonneg
    (by linarith only [gap.width]) (fun k ↦ gap.separates _ ⟨k, rfl⟩)
    (Multiset.mem_map.mpr ⟨i, by simp, hi⟩)
  obtain ⟨L, hL, hs⟩ := h45 F hF hp gap
  have hi : IndefiniteOn F.toForm (X.firstNoncompactLevel D) := by
    by_cases hsign : L.SignMoves h
    · exact hs hsign
    obtain ⟨⟨hz, hc⟩, enlarge⟩ := htrivial F hF hp gap h43 L hL hsign
    have hm : ∃ i, h ≤ L.x i := by
      by_cases he : signedContent μ = 0
      · exact (hz he).moves (h43.1 he)
      exact (h43.2 he).2.elim fun S t ↦ t.elim fun γ hγ ↦
        (hc he S γ hγ.1 hγ.2.1).moves hγ.2.2
    exact (enlarge hm).indefinite hX F hF gap.nonneg gap.width hsign hm
  obtain ⟨_, _, w, hw', _, hn'⟩ := hi
  exact (hp w hw' (by rintro rfl; simp at hn')).not_gt hn'

end

end ClassicalFPP.SectionFour
