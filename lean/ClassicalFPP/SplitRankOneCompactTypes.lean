import ClassicalFPP.SplitActiveDegrees
import ClassicalFPP.SectionFourTrivialEndNativeTypes
import ClassicalFPP.SectionFourTrivialPlaneWallLie
import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes
import ClassicalFPP.SectionFourTrivialActualTwoLineLocalDifferential
import ClassicalFPP.SectionFourTrivialPrescribedWallSequence
import ClassicalFPP.SectionFourTrivialEndReflectionFrame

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



open LieModule RealPlane
open ClassicalFPP.SplitSymplecticEnd

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))

/-- The relative roots are precisely the comparisons within a
coarse eigenspace. The signs refer to the fixed coordinate frame. -/
def SplitRelativeRoots (d y : Fin (r + 1) → ℝ) (α : ComplementaryRootSignature J) : Prop :=
  ∀ i k : Ax, (w d i < w d k ∧ w y i = w y k) ↔
    α.Crosses (prescribedWallLabel e i) (prescribedWallLabel e k)

local notation "pairs" => Fin j ⊕ Fin b
local notation "root" p:max q:max s:max =>
  (if (s : Bool) then ComplementaryRootSignature.sumFixed (.inr p : J) q
    else ComplementaryRootSignature.difference (.inr p : J) q)
local notation:max "coord" f:arg σ:arg i:arg => (exchangeSignedAxes σ (Sum.inl (f (Sum.inl i))))
local notation:max "residual" p:arg =>
  ((ComplementaryRootSignature.endBlockMap (.inr p : J)) ∘ lemma47ProductBlockLabel (n := r) e)
local notation "B₁" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)

set_option maxHeartbeats 1000000 in
/-- A vector of an active compact type of least norm, in an
arbitrary relative induction. The complement to the active block
is unrestricted. In the orthogonal cases the compact connected
group is specified by its complexified Lie algebra. -/
inductive ActiveLowestVector (d y : Fin (r + 1) → ℝ)
    (a A : ℕ) (k : Fin R → ℕ) (X : Representations.{0} (L y)) : X.V → Prop where
  | lines (p q : pairs) (hne : p ≠ q) (s : Bool)
      (hroot : SplitRelativeRoots e d y (root p (.inr q) s))
      (t : ℤ) (hmin : LeastLineDegree (splitLineExponent a p) (splitLineExponent a q) t)
      {C : Type} [Fintype C] [DecidableEq C] (f : Fin 2 ⊕ C ≃ Fin (r + 1))
      (σ : Fin (r + 1) → Bool)
      (h₀ : f (.inl 0) = e (.inr ⟨.inr p, 0⟩)) (h₁ : f (.inl 1) = e (.inr ⟨.inr q, 0⟩))
      (hσ : σ (f (.inl 0)) = false) (hσ' : σ (f (.inl 1)) = s)
      (hc : w y (coord f σ 0) = w y (coord f σ 1))
      (u : X.V) (hu : X.action (lemma47TwoLineWallLie f σ y hc planeH) u = (t : ℂ) • u) :
      ActiveLowestVector d y a A k X u
  | plane (p : pairs) (q : Fin R) (s : Bool)
      (hroot : SplitRelativeRoots e d y (root p (.inl q) s))
      (t : ℕ) (hmin : LeastThreeDegree (k q) t)
      {C : Type} [Fintype C] [DecidableEq C] (f : Fin 3 ⊕ C ≃ Fin (r + 1))
      (σ : Fin (r + 1) → Bool)
      (h₀ : ∀ i : Fin 2, f (.inl i.castSucc) = e (.inr ⟨.inl q, i⟩))
      (h₁ : f (.inl 2) = e (.inr ⟨.inr p, 0⟩))
      (hσ : ∀ i : Fin 2, σ (f (.inl i.castSucc)) = s)
      (hσ' : σ (f (.inl 2)) = false)
      (hc : ∀ i j : Fin 3, w y (coord f σ i) = w y (coord f σ j))
      {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
      [LieRingModule compactLie U] [LieModule ℂ compactLie U]
      [LieModule.IsIrreducible ℂ compactLie U]
      (u₀ : U) (hu₀ : compact_sl2.HasPrimitiveVectorWith u₀ (2 * (t : ℂ)))
      (F : U →ₗ[ℂ] X.V) (hF : ∀ (Y : compactLie) z, F ⁅Y,z⁆ =
        X.action (lemma47PlaneLineWallLie f σ y hc Y.val) (F z)) (z : U) :
      ActiveLowestVector d y a A k X (F z)
  | symplectic (p : pairs)
      (hroot : SplitRelativeRoots e d y (.end (.inr p)))
      (hmin : LeastEndExtension m A (splitLineExponent a p))
      (f : Fin (m + 1) ≃ {i // residual p i = none})
      (c : (B y) →ₐc[ℂ] B₁)
      (hc : c.comp (res y) = lemma47NativeBlockCoordinate (blockAxesOfEquiv (residual p) none f.symm))
      (F : (pointRepresentation (endNativeCompactType A false)).IntertwiningMap
        ((pointRepresentation X.coaction).comp (BialgHom.mapDomain c)))
      (u : Fin (m + 1) → ℂ) :
      ActiveLowestVector d y a A k X (F u)

end ClassicalFPP.SectionFour
