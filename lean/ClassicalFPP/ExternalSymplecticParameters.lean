import ClassicalFPP.SectionFourSelectedLines
import ClassicalFPP.SectionFourContentStagesSelectedCompatibility
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import ClassicalFPP.SectionFourTrivialQuotientExample
import Batteries.Tactic.OpenPrivate

/-! Real symplectic parameters. The last definitions are statements of
external results, in coordinates. They introduce no axioms. -/

noncomputable section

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

/-- Real quasi-split Cartan data. A plane is labelled by the absolute
compact parameter and the real character of the determinant. The
unpaired compact coordinates are signed. The line characters are
recorded before tensoring by the character of Proposition 4.2. -/
structure RealFineSupport where
  single : Multiset ℝ
  planes : Multiset (ℝ × ℝ)
  lines : Multiset (Bool × ℝ)
  regular : ∀ x ∈ single, -x ∉ single
  positive : ∀ z ∈ planes, 0 < z.1
  dominant : ∀ z ∈ planes, 0 ≤ z.2

namespace RealFineSupport

variable (d : RealFineSupport)

def compact : Multiset ℝ :=
  d.single + (d.planes.map Prod.fst + (d.planes.map Prod.fst).map Neg.neg) +
    Multiset.replicate d.lines.card 0

/-- Absolute compact and infinitesimal coordinates on nonzero blocks. -/
def blocks : Multiset (ℝ × ℝ) :=
  d.single.map (fun x ↦ (|x|, |x|)) + d.planes.map (fun z ↦ (z.1, |z.2 + z.1|)) +
    d.planes.map (fun z ↦ (z.1, |z.2 - z.1|))

def restrict (F : ℝ → ℝ) : RealFineSupport where
  single := d.single.filter (fun x ↦ F x = 0)
  planes := d.planes.filter (fun z ↦ F z.1 = 0)
  lines := d.lines
  regular x hx hn := d.regular x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hn).1
  positive z hz := d.positive z (Multiset.mem_filter.mp hz).1
  dominant z hz := d.dominant z (Multiset.mem_filter.mp hz).1

def dual : RealFineSupport where
  single := d.single.map Neg.neg
  planes := d.planes
  lines := d.lines
  regular x hx hn := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp hn
    exact d.regular y hy (neg_injective he ▸ hz)
  positive := d.positive
  dominant := d.dominant

/-- The restrictions of the compact and continuous differentials to the
Cartan axes. A conjugate pair has opposite compact entries and a common
split entry. -/
def cartan : Multiset (ℝ × ℝ) :=
  d.single.map (fun x ↦ (x, 0)) + d.planes + d.planes.map (fun z ↦ (-z.1, z.2)) +
    d.lines.map (fun z ↦ (0, z.2))

/-- The infinitesimal character on the fine Levi in a signed Weyl
frame. Here ρ is the nilradical half-sum. -/
def FineCharacter {n : ℕ} (c : Fin n → ℝ) (ξ ρ : Fin n → ℂ) : Prop :=
  ∃ ν : Fin n → ℝ, d.cartan = Finset.univ.val.map (fun i ↦ (c i, ν i)) ∧
    ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ), ∀ i,
      |ε i| = 1 ∧ c (σ i) = ε i * c i ∧
      (ξ (σ i)).re = ε i * (c i + ν i) - (ρ (σ i)).re

/-- The product of two fine inducing characters in the compact
coordinates of the two factors. The coordinates include the compact
half-sum shifts from the ambient group. -/
def Product {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) (d₁ d₂ : RealFineSupport) : Prop :=
  d.single = d₁.single + d₂.single ∧ d.planes = d₁.planes + d₂.planes ∧
    d.lines = d₁.lines + d₂.lines ∧ d₁.compact = Finset.univ.val.map u ∧
    d₂.compact = Finset.univ.val.map v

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

/-- The scalar holomorphic discrete-series coefficient, including the
trivial representation in rank zero. -/
structure ScalarHolomorphicSeries (m : ℕ) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  H : HarishChandraAction (originalSymplecticCartanPair m) V
  simple : H.IsIrreducible
  positive : H.IsUnitarizable
  v : V
  ne : v ≠ 0
  scalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
    originalCompactMatrixAction m H.compactAction X v = (((m + 1 : ℕ) : ℂ) * X.trace) • v
  lower : ∀ X : symmetricMatrices (Fin m), H.lieAction
    ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) v = 0

attribute [instance] ScalarHolomorphicSeries.addV ScalarHolomorphicSeries.modV

/-- The assignment of a real parameter to a Harish-Chandra module. -/
abbrev SymplecticParameterRelation :=
  ∀ n : ℕ, GKModule.{0} (originalSymplecticCartanPair n).pairCoordinates → RealFineSupport → Prop

section Character

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : HarishChandraAction (originalSymplecticCartanPair n) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData n).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : Theorem23Statement (originalSymplecticCartanPair n))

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

/-- The zero-grade factor of any proper coarsening of the compact
parameter, with the same normalization of its zero-block lines. -/
def CompatibleSymplecticRestriction (paramRel : SymplecticParameterRelation) (d : RealFineSupport) : Prop :=
  ∀ (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ t, F (-t) = -F t)
    (hc : F ∘ signedContent μ ≠ 0),
    let c := F ∘ signedContent μ
    let C := contentTransformBottomLayerCartan n μ hμ F hm ho hc
    let Q := contentTransformParabolic n μ hμ F hm ho hc
    let I := contentTransformBottomLayerInput n μ hμ F hm ho hc X δ hX hδ hw
    let d₀ := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
    ∀ S : LeviTensorFactors c (zeroContentProductAxes c)
        (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
        (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing,
      paramRel _ (zeroGradeHarishChandraAction d₀ (zeroContentProductAxes_zero_grading c)
        S.W S.W_harishChandra).toGKModule (d.restrict F)

end Character

/-- Harish-Chandra parameters of the discrete series on the symplectic
factor, up to the compact Weyl group. -/
abbrev DiscreteSeriesParameter :=
  ∀ n : ℕ, GKModule.{0} (originalSymplecticCartanPair n).pairCoordinates → Multiset ℝ → Prop

def holomorphicParameter (m : ℕ) : Multiset ℝ :=
  Finset.univ.val.map (fun i : Fin m ↦ (i.val : ℝ) + 1)

/-- At rank zero the only parameter is empty and its module is the trivial line. -/
def HasDiscreteParameter (Δ : DiscreteSeriesParameter) (m : ℕ)
    (H : GKModule.{0} (originalSymplecticCartanPair m).pairCoordinates) (ξ : Multiset ℝ) : Prop :=
  if m = 0 then ξ = 0 ∧ Nonempty (H ≅ GKModule.trivialCoefficients _ (ModuleCat.of ℂ ℂ))
  else Δ m H ξ

/-- Asgari–Schmidt, §3.5, pp. 184–185, with k = m+1 > m. -/
def HolomorphicDiscreteSeriesStatement (Δ : DiscreteSeriesParameter) : Prop :=
  ∀ m, 0 < m → ∃ H : ScalarHolomorphicSeries m, Δ m H.H.toGKModule (holomorphicParameter m)

open private trivialLineHC trivialLineHC_simple trivialLineHC_unitary
  from ClassicalFPP.SectionFourTrivialQuotientExample

theorem holomorphic_series {Δ : DiscreteSeriesParameter} (h : HolomorphicDiscreteSeriesStatement Δ)
    (m : ℕ) : ∃ H : ScalarHolomorphicSeries m,
      HasDiscreteParameter Δ m H.H.toGKModule (holomorphicParameter m) := by
  obtain _ | m := m
  · let H := trivialLineHC (originalSymplecticCartanPair 0)
    have hs (X : Matrix (Fin 0) (Fin 0) ℂ) : originalCompactMatrixAction 0 H.compactAction X 1 =
        (((0 + 1 : ℕ) : ℂ) * X.trace) • (1 : ℂ) := by
      rw [show X = 0 by ext i; exact Fin.elim0 i, map_zero, LinearMap.zero_apply,
        Matrix.trace_zero, mul_zero, zero_smul]
    refine ⟨⟨ℂ, H, trivialLineHC_simple _, trivialLineHC_unitary _, 1, one_ne_zero, hs,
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
  ∀ (n : ℕ) (Y : GKModule.{0} (originalSymplecticCartanPair n).pairCoordinates)
    (d : RealFineSupport), paramRel n Y d →
    ∀ (m R j b A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i)
      (H : GKModule.{0} (originalSymplecticCartanPair m).pairCoordinates),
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

/-- SR–V, Proposition 4.1(c), applied to the fine correspondent, and
the Harish-Chandra formula for the infinitesimal character. The
coefficient on a line is recorded before the shift of Proposition 4.2.
The Cartan is maximally split in the fine Levi. -/
def FineCharacterStatement (paramRel : SymplecticParameterRelation) : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction (originalSymplecticCartanPair n) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)), X.IsIrreducible →
    (originalNativeCompactWeightData n).IsLowest X.compactAction δ →
    (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) →
    IsCompactParameter μ (signedContent μ) →
    ∀ (Λ : Module.Dual ℂ (originalNativeFullCartan n)),
    X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ) →
    (∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0) →
    let B := originalNativeFullWeightBasis n
    if hc : signedContent μ ≠ 0 then
      ∀ Z : CorrespondingLeviDatum (originalContentBottomLayerCartan n μ hμ hc) X
        (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
        (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))),
      ∃ d, paramRel n X.toGKModule d ∧ (∀ z ∈ d.lines, 0 ≤ z.2) ∧
        d.FineCharacter (signedContent μ) (B.repr Z.parameter)
          (B.repr (originalContentParabolic n μ hμ hc).rhoU)
    else ∃ d, paramRel n X.toGKModule d ∧ (∀ z ∈ d.lines, 0 ≤ z.2) ∧
      d.FineCharacter (signedContent μ) (B.repr Λ) 0

/-- Product compatibility of the fine Cartan parametrization under
relative cohomological induction (SR–V, Proposition 2.12 and Theorem
2.13(b), followed by Proposition 4.1 on the fine factors). Both the
relative subquotient and the actual tensor decomposition are required. -/
def FineStagesStatement (paramRel : SymplecticParameterRelation) : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (V : Type) [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction (originalSymplecticCartanPair n) V)
    (Z : CorrespondingLeviDatum (originalContentBottomLayerCartan n μ hμ hc) X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
    (d : RealFineSupport), X.IsIrreducible → IsCompactParameter μ (signedContent μ) →
    paramRel n X.toGKModule d →
    ∀ (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ t, F (-t) = -F t)
      (hs : F ∘ signedContent μ ≠ 0),
    let c := F ∘ signedContent μ
    let C := contentTransformBottomLayerCartan n μ hμ F hm ho hs
    let Q := contentTransformParabolic n μ hμ F hm ho hs
    let α := originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
    let d₀ := c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr
    ∀ W : GKModule.{0} Q.leviPair, W.IsHarishChandra → W.IsIrreducible →
      RelativePacketSubquotient (contentTransformNestedData n μ hμ hc F hm ho hs)
        C (@Sub.sub C.Weight inferInstance α (Q.rhoU.comp C.includeCompact)) Z.inducing W →
    ∀ S : LeviTensorFactors c (zeroContentProductAxes c)
        (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
        (Q.leviPairConjugation C.realAdjoint) W,
      ∃ d₁ d₂, d.Product (signedContent μ ∘ (zeroContentProductAxes c).symm ∘ Sum.inl)
          (signedContent μ ∘ (zeroContentProductAxes c).symm ∘ Sum.inr) d₁ d₂ ∧
        paramRel _ (zeroGradeHarishChandraAction d₀ (zeroContentProductAxes_zero_grading c)
          S.W S.W_harishChandra).toGKModule d₂

/-- Naturality of the fine Cartan correspondence under the involution
of the symplectic group reversing the compact chamber. -/
def FineReflectionStatement (paramRel : SymplecticParameterRelation) : Prop :=
  ∀ (n : ℕ) (Y : GKModule.{0} (originalSymplecticCartanPair n).pairCoordinates)
    (d : RealFineSupport), paramRel n Y d → paramRel n ((centralDualFunctor n).obj Y) d.dual

abbrev SymplecticParameterLaws (paramRel : SymplecticParameterRelation) :=
  FineCharacterStatement paramRel ∧ FineStagesStatement paramRel ∧ FineReflectionStatement paramRel

/-- The real one-dimensional characters of a dominant ordinary
presentation with linear discrete Levi. The three coordinate systems
are the minimal parabolic, a Levi with discrete planes, and the
corresponding split flags. Each requires the actual quotient map. -/
inductive OrdinaryRealLines {r : ℕ} (Y : GKModule.{0} (originalSymplecticCartanPair r).pairCoordinates) :
    Multiset (Bool × ℝ) → Prop where
  | principal : ∀ (j : ℕ) (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      ZeroFinePrincipalData.IsDominant ν →
      (∀ i, (ZeroFinePrincipalData.splitCoordinate ν i).im = 0) →
      ComparisonData.IsPrescribedQuotient Y
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν) →
      OrdinaryRealLines Y (Finset.univ.val.map (fun i ↦
        (decide (i ∈ S.val), (ZeroFinePrincipalData.splitCoordinate ν i).re)))
  | linear : ∀ (s j b : ℕ) (hs : 2 * s ≤ r) (hp : 0 < s) (η : Fin r → ℤ) (hη : Antitone η)
      (hlen : 2 * s + j + b = r)
      (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
      (k : LinearLeviPlaneIndices (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}) → ℕ) (J : OrdinaryInduction.SRV.InductionGeometry
        (centralOriginalCartanGeometry s hs hp η hη hlen hform)
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
      (Z : GKModule.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ (centralOriginalCartanGeometry s hs hp η hη hlen hform).splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J →
      (∀ i, 2 ≤ k i) → J.IsDominant ν →
      (∀ (x : (centralOriginalCartanGeometry s hs hp η hη hlen hform).splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) →
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) →
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z k
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) →
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y (J.data.ordinaryFrom Z ν) →
      OrdinaryRealLines Y (Finset.univ.val.map (fun i : centralOrdinaryLineIndices (n := r) s ↦
        (decide (i ∈ S), centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val)))
  | flag : ∀ {R j b : ℕ} (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i)
      (e : Fin 0 ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin r)
      (g : Lemma47SplitBlock R j b → ℝ) (hg : ∀ i, 0 < g i) (hi : Function.Injective g)
      (t : Lemma47SplitBlock R j b → ℂ),
      (∀ i, conj (t i) = t i) → (∀ i, 0 ≤ (t i).re) →
      (∀ i u, g i < g u → (t i).re ≤ (t u).re) →
      ComparisonData.IsPrescribedQuotient Y
        (lemma47SplitStandardModule e g hg hi 1 k
          (fun i ↦ lt_of_lt_of_le (by decide) (hk i))
          (GKModule.trivialCoefficients _ (ModuleCat.of ℂ ℂ)) t) →
      OrdinaryRealLines Y (Finset.univ.val.map (fun i : Fin j ⊕ Fin b ↦ (i.isLeft, (t (.inr i)).re)))

/-- Uniqueness of the real line characters in the cuspidal support.
Apply positive Langlands uniqueness (Adams–van Leeuwen–Trapa–Vogan,
Theorem 6.1) and disjointness of unitary inductions on each equal
exponent Levi (Clare–Crisp–Higson, Theorem 5.9). -/
def RealLineSupportUniqueness : Prop :=
  ∀ (r : ℕ) (Y : GKModule.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (L L' : Multiset (Bool × ℝ)), OrdinaryRealLines Y L → OrdinaryRealLines Y L' → L = L'

end ClassicalFPP.SectionFour
