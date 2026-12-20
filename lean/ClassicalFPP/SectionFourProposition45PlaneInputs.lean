import ClassicalFPP.SectionFourProposition45QuotientTransport
import ClassicalFPP.SectionFourProposition45Auxiliary
import ClassicalFPP.SectionFourProposition45PlaneMap
import ClassicalFPP.SectionFourProposition45PlaneHaar
import ClassicalFPP.SectionFourProposition45WallDegree
import ClassicalFPP.SectionFourProposition45OppositeRay
import ClassicalFPP.SectionFourOrdinaryHaarPairing
import ClassicalFPP.SectionFourZeroSignFlagStages
import ClassicalFPP.SectionFourCentralDualSplitFlag

/-! Algebraic intertwining and tempered decomposition for the mixed sign deformation. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

section Planes

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hp : 0 < s)
  (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P₀" => originalSymplecticCartanPair r
local notation "I₀" => centralOriginalInductionGeometry s hs hp η hη hlen hform
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Pℓ" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform

/-- The algebraic form of the restriction of the normalized
intertwining operator to a common coarser Levi. Both flags refine the
coarse parabolic, so the change takes place entirely inside its Levi.
The stages isomorphisms are specified by their composite evaluations.
For adjacent flags this is Knapp--Stein II, Proposition 7.5, including
the equality of the normalizing factors. The general case follows by
composing adjacent changes inside the common Levi. -/
private def splitFlagKnappSteinLiftsInStages {V I W : Type}
    [AddCommGroup W] [Module ℂ W]
    (d : I → Fin r → ℝ) (Z : ∀ a, PairModule.{0} (lemma47SplitLeviPair (d a)))
    (fibre : ∀ a, (Z a).V ≃ₗ[ℂ] W)
    (frame : ∀ a, ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)) →ₐ[ℂ] ℂ) →
      (O →ₐ[ℂ] ℂ))
    (φ : V → I → ℝ → ℂ)
    (F : AlgebraicKnappSteinFamily (fun v a ↦
      ((lemma47SplitNormalizedData (d a)).parameterFunctor
        (zeroPrincipalStageParameter (d a) (φ v a)) (P₀).preservesBracket).obj (Z a))) : Prop :=
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
  let hP := (P₀).preservesBracket
  let X (v : V) (a : I) := ((lemma47SplitNormalizedData (d a)).parameterFunctor
    (zeroPrincipalStageParameter (d a) (φ v a)) hP).obj (Z a)
  let E (v : V) (a : I) := (lemma47SplitNormalizedData (d a)).parameterEvaluation hP
    (zeroPrincipalStageParameter (d a) (φ v a)) (Z a)
  ∀ v a b (h : F.regular v a b) (c : Fin r → ℝ),
    (∀ p q, w c p < w c q → w (d a) p < w (d a) q) →
    (∀ p q, w c p < w c q → w (d b) p < w (d b) q) →
    ∀ (f₁ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
        (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)))
      (hf₁ : f₁.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction (d a))
      (B₁ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)))
      (f₂ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
        (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d b)))
      (hf₂ : f₂.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction (d b))
      (B₂ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d b)))
      (ψ ω₁ ω₂ : ℝ → ℂ),
      (∀ i, φ v a (d a i) = ψ (c i) + ω₁ (d a i)) →
      (∀ i, φ v b (d b i) = ψ (c i) + ω₂ (d b i)) →
      let hQ := splitStage_levi_preservesBracket c
      let N₁ := splitStageNormalizedData (d a) c f₁ hf₁ B₁
      let N₂ := splitStageNormalizedData (d b) c f₂ hf₂ B₂
      let χ₁ := splitStageInnerParameter (d a) c f₁ hf₁ B₁ (zeroPrincipalStageParameter (d a) ω₁)
      let χ₂ := splitStageInnerParameter (d b) c f₂ hf₂ B₂ (zeroPrincipalStageParameter (d b) ω₂)
      let T₁ := (N₁.parameterFunctor χ₁ hQ).obj (Z a)
      let T₂ := (N₂.parameterFunctor χ₂ hQ).obj (Z b)
      let e₁ := N₁.parameterEvaluation hQ χ₁ (Z a)
      let e₂ := N₂.parameterEvaluation hQ χ₂ (Z b)
      let outerData := lemma47SplitNormalizedData c
      let χ := zeroPrincipalStageParameter c ψ
      let outerInduction := outerData.parameterFunctor χ hP
      let eO (coefficient : PairModule.{0} (lemma47SplitLeviPair c)) := outerData.parameterEvaluation hP χ coefficient
      ∀ (j₁ : X v a ≅ outerInduction.obj T₁) (j₂ : X v b ≅ outerInduction.obj T₂),
        (e₁.comp (eO T₁)).comp (PairModule.linearMap j₁.hom) = E v a →
        (e₂.comp (eO T₂)).comp (PairModule.linearMap j₂.hom) = E v b →
        ∃ stageOperator : T₁ ⟶ T₂,
          F.operator v a b h ≫ j₂.hom = j₁.hom ≫ outerInduction.map stageOperator ∧
          (∀ (p q : Fin r ⊕ Fin r) (hpq : w (d a) p < w (d a) q) (hc : w c p = w c q),
            w (d b) q < w (d b) p →
            (∀ i, w (d a) i = w (d a) p → i = p) →
            (∀ i, w (d a) i = w (d a) q → i = q) →
            (∀ i j, w c i = w c j → w (d a) i < w (d a) j →
              (i = p ∧ j = q) ∨ (i = oppositeSignedSplitAxis q ∧ j = oppositeSignedSplitAxis p)) →
            1 < ((χ₁.differential (zeroSignFlagStageCoroot (d a) c p q)).re) →
            let hn : p ≠ q := fun he ↦ (ne_of_lt hpq) (congrArg (w (d a)) he)
            let J := zeroSignFlagWallRankOneLieHom c hc hn
            ∀ (b₁ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)) →ₐ[ℂ] ℂ) (ε : ℤ),
              zeroSignWallCirclePoint c hc hn (-1) = b₁.comp f₁.toAlgHom →
              (ε = 0 ∨ ε = 1) →
              (∀ z, atPoint b₁ (Z a).coaction z = (-1 : ℂ) ^ ε • z) →
              ∃ α : ℂ, α ≠ 0 ∧
                ∀ x ∈ (T₁.action (J RealPlane.planeH)).eigenspace (ε : ℂ),
                  fibre b (e₂ (PairModule.linearMap stageOperator x)) = α • fibre a (e₁ x)) ∧
          -- The normalized GL(3) restriction on the lowest SO(3)-type.
          -- The O(2) torus point has parameter 2 in the discrete plane
          -- and is the identity on every other ordinary block.
          let axis := Sum.map (centralSplitAxis s hs) (centralSplitAxis s hs)
          ∀ (p q : Fin r ⊕ Fin r),
            w (d a) p < w (d a) q → w (d b) q < w (d b) p →
            w c p ≠ 0 →
            (∀ i, w c i = w c p ↔ axis i = axis p ∨ axis i = axis q) →
            Fintype.card (lemma47SplitFibre c (w c p)) = 3 →
            (∀ i j, w c i = w c j → w (d a) i < w (d a) j →
              (axis i = axis p ∧ axis j = axis q) ∨
                (axis i = oppositeSignedSplitAxis (axis q) ∧
                  axis j = oppositeSignedSplitAxis (axis p))) →
            ∀ (k : Fin s),
              (Sum.elim id id (axis p) = centralOrdinaryPairedAxis s hs k ∨
                Sum.elim id id (axis q) = centralOrdinaryPairedAxis s hs k) →
              ∀ (y : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)) →ₐ[ℂ] ℂ),
                (∀ l : Fin s, (frame a y).comp (centralOrdinaryPlaneIsotropicCoordinate s hs
                  (centralOrdinaryPairedAxis s hs l) l.isLt).toAlgHom =
                    RealPlane.planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal l k)) →
                (∀ l : L, frame a y (centralOrdinaryLineCharacter s hs l : O) = 1) →
                ((centralOrdinaryComplexFiberCoefficient s hs
                  (centralOrdinaryPairedAxis s hs k)).map (frame a y)).det = 1 →
                (∀ l, l ≠ centralOrdinaryPairedAxis s hs k →
                  (centralOrdinaryComplexFiberCoefficient s hs l).map (frame a y) = 1) →
                let C := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
                let x := y.comp f₁.toAlgHom
                ∀ {n : ℕ} (D : TauCeti.Comodule ℂ C (Fin n → ℂ)),
                  Submodule.span ℂ {u | ∃ z : ℤ, |z| ≤ 2 ∧ atPoint x D u = (2 : ℂ) ^ z • u} = ⊤ →
                  letI := D
                  letI := T₁.coaction
                  ∃ α : ℂ, α ≠ 0 ∧
                    ∀ (f : TauCeti.Comodule.Hom ℂ C (Fin n → ℂ) T₁.V) u,
                      atPoint x D u = (4 : ℂ) • u →
                      fibre b (e₂ (PairModule.linearMap stageOperator (f u))) = α • fibre a (e₁ (f u))

section FramedInducingCoefficient

/-- The finite direct-sum consequence of the Knapp--Stein commuting
algebra theorem (Intertwining Operators II, Theorem 13.4), applied at
zero continuous parameter in the coarse split Levi. The fine
coefficient is the prescribed tensor of degree-two discrete planes and
line characters, transported by the specified compact frame and the
identity of the associated fine Levis. All modules are algebraic
Harish--Chandra modules. -/
axiom mixedSplitStage_tempered_decomposition
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : PairModule.{0} J.leviPair)
    (S : Finset L)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (e : O ≃ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    (he : ∀ q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐ[ℂ] ℂ,
      centralOrdinaryFramePoint hs *
        WithConv.toConv (q.comp (lemma47SplitCompactComplexRestriction x.val).toAlgHom) =
      WithConv.toConv ((q.comp e.toBialgHom.toAlgHom).comp J.data.outer.parabolicData.compact.coordinate.toAlgHom) *
        centralOrdinaryFramePoint hs)
    (jₓ : lemma47OriginalSplitLeviLie r x.val →ₗ⁅ℂ⁆ (G).levi)
    (hjₓ : ∀ X, (jₓ X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val)
    (hinc : ∀ D, jₓ ((lemma47SplitLeviPair x.val).inclusion D) =
      J.leviPair.inclusion (coordinateTangentMap e.toBialgHom D))
    (hadj : ∀ q X, jₓ (atPoint q (lemma47SplitLeviPair x.val).adjoint X) =
      atPoint (q.comp e.toBialgHom.toAlgHom) J.leviPair.adjoint (jₓ X))
    (hBX : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    (d c : Fin r → ℝ)
    (hd : ∀ p q : Fin r ⊕ Fin r, OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val q ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q)
    (eD : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
    (heD : eD.comp (lemma47SplitCompactComplexRestriction x.val) = lemma47SplitCompactComplexRestriction d)
    (href : ∀ p q : Fin r ⊕ Fin r, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c p <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c q →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q)
    (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d)) :
    let Zfr := pairCoordinateTransport J.leviPair (lemma47SplitLeviPair x.val)
      e.toBialgHom jₓ hinc hadj hBX Z
    let Zd := (lemma47AssociatedLeviTransport x.val d hd eD heD).obj Zfr
    let M := splitStageNormalizedData d c f hf hB
    let ξ := splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d (fun _ ↦ 0))
    let U₀ := (M.parameterFunctor ξ (splitStage_levi_preservesBracket c)).obj Zd
    ∃ (k : ℕ) (U : Fin k → PairModule.{0} (lemma47SplitLeviPair c)) (b : Bicone U),
      Nonempty b.IsBilimit ∧ (∀ i, (U i).IsIrreducible) ∧ Nonempty (U₀ ≅ b.pt)

set_option allowUnsafeReducibility true in
attribute [local reducible] lemma47AssociatedLeviTransport lemma47AssociatedParabolicInduction

set_option maxHeartbeats 1100000 in
/-- The normalized Knapp--Stein family on the associated split flags
of the given discrete-plane and line coefficient. The common real
parameter is written in the fixed split coordinates. Each signed
block uses the continuous character with that exact differential.
Regularity here is for the forward operators with nonnegative
parameters on all crossed roots. It uses a normalization regular in
the positive direction and Knapp--Stein II, Proposition 8.5, for the
roots of parameter zero. The meromorphic identity specializes to the
regular cocycle of Theorem 8.4. -/
axiom mixedSplitFlag_normalized_knappStein_family
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : PairModule.{0} J.leviPair)
    (S : Finset L)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (Pℓ) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (e : O ≃ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    (he : ∀ q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐ[ℂ] ℂ,
      centralOrdinaryFramePoint hs *
        WithConv.toConv (q.comp (lemma47SplitCompactComplexRestriction x.val).toAlgHom) =
      WithConv.toConv ((q.comp e.toBialgHom.toAlgHom).comp J.data.outer.parabolicData.compact.coordinate.toAlgHom) *
        centralOrdinaryFramePoint hs)
    (jₓ : lemma47OriginalSplitLeviLie r x.val →ₗ⁅ℂ⁆ (G).levi)
    (hjₓ : ∀ X, (jₓ X).val = atPoint (centralOrdinaryFramePoint hs).ofConv (P₀).adjoint X.val)
    (hinc : ∀ D, jₓ ((lemma47SplitLeviPair x.val).inclusion D) =
      J.leviPair.inclusion (coordinateTangentMap e.toBialgHom D))
    (hadj : ∀ q X, jₓ (atPoint q (lemma47SplitLeviPair x.val).adjoint X) =
      atPoint (q.comp e.toBialgHom.toAlgHom) J.leviPair.adjoint (jₓ X))
    (hBX : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    {V I : Type}
    (d : I → Fin r → ℝ)
    (hd : ∀ a p q, OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val q ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d a) p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d a) q)
    (eD : ∀ a, (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)))
    (heD : ∀ a, (eD a).comp (lemma47SplitCompactComplexRestriction x.val) =
      lemma47SplitCompactComplexRestriction (d a))
    (u : V → Fin r → ℝ) (φ : V → I → ℝ → ℂ)
    (hφodd : ∀ v a z, φ v a (-z) = -φ v a z)
    (hφaxis : ∀ v a k, φ v a (d a k) = (u v k : ℂ)) :
    let Zfr := pairCoordinateTransport J.leviPair (lemma47SplitLeviPair x.val)
      e.toBialgHom jₓ hinc hadj hBX Z
    let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin r)
    let X (v : V) (a : I) :=
      (lemma47AssociatedParabolicInduction x.val (d a) (hd a) (eD a) (heD a)
        (zeroPrincipalStageParameter (d a) (φ v a))).obj Zfr
    let ev (v : V) (a : I) :=
      (lemma47SplitNormalizedData (d a)).parameterEvaluation (P₀).preservesBracket
        (zeroPrincipalStageParameter (d a) (φ v a))
        ((lemma47AssociatedLeviTransport x.val (d a) (hd a) (eD a) (heD a)).obj Zfr)
    ∃ F : AlgebraicKnappSteinFamily X,
      (∀ v a b c, F.regular v a b → F.regular v b c → F.regular v a c) ∧
      (∀ v a b, (∀ p q, w (d a) p < w (d a) q → w (d b) q < w (d b) p →
        w (u v) p ≤ w (u v) q) → F.regular v a b) ∧
      F.CompactInvariantOfCrossedParameters (W := Zfr.V) (fun a ↦ w (d a)) (fun v ↦ w (u v))
        (fun v a ↦ (lemma47AssociatedLeviFibre x.val (d a) (hd a) (eD a) (heD a) Zfr).toLinearMap.comp (ev v a)) ∧
      splitFlagKnappSteinLiftsInStages (V := V) (I := I) (W := Zfr.V) hs d
        (fun a ↦ ((lemma47AssociatedLeviTransport x.val (d a) (hd a) (eD a) (heD a)).obj Zfr))
        (fun a ↦ lemma47AssociatedLeviFibre x.val (d a) (hd a) (eD a) (heD a) Zfr)
        (fun a q ↦ q.comp ((eD a).toAlgHom.comp e.toBialgHom.toAlgHom)) φ F ∧
      -- Langlands' positive image theorem on each tempered summand
      -- after the Knapp--Stein restriction to the coarse Levi.
      ∀ v a b (hab : F.regular v a b) (c : Fin r → ℝ),
        (∀ p q, w c p < w c q → w (d a) p < w (d a) q) →
        (∀ p q, w (d b) p < w (d b) q ↔ w (d a) q < w (d a) p) →
        (∀ p q, w c p < w c q ↔ w (u v) p < w (u v) q) →
        ∀ (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
            (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)))
          (hf : f.comp (lemma47SplitCompactComplexRestriction c) =
            lemma47SplitCompactComplexRestriction (d a))
          (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (d a)))
          (ψ : ℝ → ℂ),
          (∀ t, ψ (-t) = -ψ t) →
          (∀ i, φ v a (d a i) = ψ (c i) + 0) →
          let Z := ((lemma47AssociatedLeviTransport x.val (d a) (hd a) (eD a) (heD a)).obj Zfr)
          let M := splitStageNormalizedData (d a) c f hf hB
          let ξ := splitStageInnerParameter (d a) c f hf hB (zeroPrincipalStageParameter (d a) (fun _ ↦ 0))
          let hQ := splitStage_levi_preservesBracket c
          let U := (M.parameterFunctor ξ hQ).obj Z
          let N := lemma47SplitNormalizedData c
          let χ := zeroPrincipalStageParameter c ψ
          let outerInduction := N.parameterFunctor χ (P₀).preservesBracket
          ∀ (e : X v a ≅ outerInduction.obj U),
            ((M.parameterEvaluation hQ ξ Z).comp
              (N.parameterEvaluation (P₀).preservesBracket χ U)).comp
                (PairModule.linearMap e.hom) = ev v a →
            ∀ {k : ℕ} {summands : Fin k → PairModule.{0} (lemma47SplitLeviPair c)}
              (B : Bicone summands), B.IsBilimit → (∀ t, (summands t).IsIrreducible) →
              ∀ (eT : U ≅ B.pt) (t : Fin k),
                SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData r)
                  (outerInduction.map (B.ι t ≫ eT.inv) ≫ e.inv ≫ F.operator v a b hab)

end FramedInducingCoefficient

end Planes

end ClassicalFPP.SectionFour
