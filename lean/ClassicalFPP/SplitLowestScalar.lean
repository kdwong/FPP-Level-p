import AlgebraicFPP.Symplectic.SplitPair
import AlgebraicFPP.HCForms
import ClassicalFPP.SplitRankOneCompactTypes
import ClassicalFPP.SplitRelativeExponents

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {r : ℕ}
local notation "Ax" => Fin (r + 1) ⊕ Fin (r + 1)
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie (r + 1) a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie (r + 1) a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair (r + 1)

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (r + 1))
local notation "E" => symplecticComplexification (I := Fin (r + 1))
local notation "P" => (originalSymplecticCartanPair (r + 1)).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)



/-- The lowest compact type normalization, in an unreflected
compact realization of opposite *relative* inductions with a
strictly positive real parameter. The two evaluations take their
values in the same discrete series, via the given identifications.

Adams--van Leeuwen--Trapa--Vogan, *Unitary representations of real
reductive groups*, Prop. 14.2 at t = 1 (uniqueness and normalization),
applied to the active factor. For the product with the other Levi
factors the integral is the identity on those factors, by the
restriction formula of Knapp--Stein II, Prop. 7.5. For odd circle
weights use the unreflected convention of the proof of AVTV,
Prop. 10.7(5), pp. 62--63, before translation by the reflection.

The compact types in this statement are expressed in rank-one
coordinates. On O(2) the two signs specify the parity of the
circle degree. On SO(3) the type of degree j has weights -j to j,
and the discrete plane has absolute degrees k + 2s. At the
symplectic end the compact types of the holomorphic discrete series
are generated from the scalar type by the symmetric square of the
defining representation (Asgari--Schmidt, §3.5). Interlacing
(Molev, Theorem 2.1) bounds the first m coordinates from below by
the scalar. The inequalities defining the three least degrees are
hypotheses on the compact types, including the parity at the end.

https://math.mit.edu/~dav/hermitianFormsSMFfinalC.pdf
https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf
https://sites.math.unt.edu/~schmidt/papers/siegel_rep.pdf
https://arxiv.org/pdf/math/0211289 -/
def RelativeLowestScalarStatement : Prop :=
  ∀ {r m R j b : ℕ}
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (A : ℕ) (hA : m < A) (a : ℕ)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (hk₂ : ∀ i, 2 ≤ k i)
    (H : Langlands.HarishChandra.HC.{0} (splitSymplecticPresentation m).pair)
    (irreducible : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible) (unitary : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (z : H.obj.V) (hz : z ≠ 0)
    (scalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X z = ((A : ℂ) * X.trace) • z)
    (lower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) z = 0)
    {d₁ d₂ y ν : Fin (r + 1) → ℝ}
    {Z₁ : Representations.{0} (lemma47SplitLeviPair d₁)}
    {Z₂ : Representations.{0} (lemma47SplitLeviPair d₂)}
    (M : SplitStage (fullLeviFibre d₁ Z₁) y) (M' : SplitStage (fullLeviFibre d₂ Z₂) y)
    (j₁ : Z₁.V ≃ₗ[ℂ] (lemma47SplitInducingCoefficient e d hd he a k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)).V)
    (j₂ : Z₂.V ≃ₗ[ℂ] (lemma47SplitInducingCoefficient e d hd he a k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)).V)
    (h₁ : (fullLeviFibre (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (lemma47SplitInducingCoefficient e d hd he a k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))).Identifies
      (fullLeviFibre d₁ Z₁) j₁)
    (h₂ : (fullLeviFibre (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (lemma47SplitInducingCoefficient e d hd he a k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))).Identifies
      (fullLeviFibre d₂ Z₂) j₂)
    (hM : M.HasExponent ν) (hM' : M'.HasExponent ν)
    (hop : StrictRelativeOpposition d₁ d₂ y ν)
    (T : M.standard ⟶ M'.standard) (hT : T ≠ 0),
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, ActiveLowestVector e d₁ y a A k M.standard v →
      j₂ (M'.evaluation (Representations.linearMap T v)) = c • j₁ (M.evaluation v)

end ClassicalFPP.SectionFour
