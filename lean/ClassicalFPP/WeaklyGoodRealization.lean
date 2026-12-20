import ClassicalFPP.AlgebraicCohomology
import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.WeaklyGoodRange
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import Mathlib.LinearAlgebra.Trace

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g w

variable {A₀ : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private abbrev rootSpaceAt (C : PositiveCartan 𝔤) (α : C.h.root) :=
  rootSpace C.h (α.1 : C.h → ℂ)

private def stabilizerIdeal (P : CartanPair A₀ g₀) (H : 𝔤) : Ideal A :=
  Ideal.span (Set.range fun f : Module.Dual ℂ 𝔤 ↦
    TensorProduct.lid ℂ A (f.rTensor A (P.adjoint.coact H - H ⊗ₜ[ℂ] (1 : A))))

variable {B : Type a} [CommRing B] [HopfAlgebra ℂ B]

/-- A proper theta-stable parabolic with its real Levi, presented by a grading
element in the imaginary compact Cartan. The compact Levi is the algebraic
stabilizer of that element, given by its coordinate quotient. -/
structure ProperThetaStableParabolic (P : CartanPair A₀ g₀) (B : Type a)
    [CommRing B] [HopfAlgebra ℂ B] where
  C : PositiveCartan 𝔤
  grading : C.h
  imaginary_compact : ∃ T : P.kReal, (grading : 𝔤) = Complex.I ⊗ₜ[ℝ] (T : g₀)
  grading_real : ∀ α : C.h.root, (α.1 grading).im = 0
  adapted : ∀ α : C.h.root, C.rootBase.IsPos α → 0 ≤ (α.1 grading).re
  q : LieSubalgebra ℂ 𝔤
  l : LieSubalgebra ℂ 𝔤
  parabolic_space : q.toSubmodule =
    C.h.toSubmodule ⊔ ⨆ α : C.h.root, ⨆ (_ : 0 ≤ (α.1 grading).re),
      (rootSpaceAt C α).toSubmodule
  levi_space : l.toSubmodule =
    C.h.toSubmodule ⊔ ⨆ α : C.h.root, ⨆ (_ : (α.1 grading).re = 0),
      (rootSpaceAt C α).toSubmodule
  proper : q ≠ ⊤
  theta_stable : ∀ Y : 𝔤, (P.theta.toLinearMap.baseChange ℂ Y ∈ q) ↔ Y ∈ q
  cartan_le_levi : C.h ≤ l
  levi_le_parabolic : l ≤ q
  projection : q →ₗ⁅ℂ⁆ l
  projection_levis : ∀ T : l, projection (LieSubalgebra.inclusion levi_le_parabolic T) = T
  projection_kernel : ∀ Y : q, projection Y = 0 ↔
    (Y : 𝔤) ∈ positiveRootSubalgebra C.h grading
  restriction : A →ₐc[ℂ] B
  restriction_surjective : Function.Surjective restriction
  restriction_kernel : RingHom.ker restriction.toAlgHom.toRingHom = stabilizerIdeal P grading
  compactInclusion : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ A
  compact_differential : ∀ D,
    tangentFunctional A (compactInclusion D) =
      (tangentFunctional B D).comp restriction.toCoalgHom.toLinearMap
  ambientPair : AlgebraicPair B 𝔤
  parabolicPair : AlgebraicPair B q
  leviPair : AlgebraicPair B l
  ambient_inclusion : ambientPair.inclusion = P.inclusion.comp compactInclusion
  ambient_adjoint :
    letI := P.adjoint
    ambientPair.adjoint = TauCeti.Comodule.Corestrict restriction.toCoalgHom
  parabolic_inclusion : q.incl.comp parabolicPair.inclusion = ambientPair.inclusion
  levi_inclusion : l.incl.comp leviPair.inclusion = ambientPair.inclusion
  parabolic_adjoint : (TensorProduct.map q.incl.toLinearMap LinearMap.id).comp
    parabolicPair.adjoint.coact = ambientPair.adjoint.coact.comp q.incl.toLinearMap
  levi_adjoint : (TensorProduct.map l.incl.toLinearMap LinearMap.id).comp
    leviPair.adjoint.coact = ambientPair.adjoint.coact.comp l.incl.toLinearMap
  radicalCoaction : TauCeti.Comodule ℂ B (positiveRootSubalgebra C.h grading)
  radical_adjoint :
    let i := (positiveRootSubalgebra C.h grading).incl.toLinearMap
    (TensorProduct.map i LinearMap.id).comp radicalCoaction.coact = ambientPair.adjoint.coact.comp i
  radicalAction : q →ₗ⁅ℂ⁆ Module.End ℂ (positiveRootSubalgebra C.h grading)
  radical_lie : ∀ Y v, ((radicalAction Y v : positiveRootSubalgebra C.h grading) : 𝔤) =
    ⁅(Y : 𝔤), (v : 𝔤)⁆

namespace ProperThetaStableParabolic

variable {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

abbrev u := positiveRootSubalgebra Q.C.h Q.grading

abbrev RadicalRoot := {α : Q.C.h.root // 0 < (α.1 Q.grading).re}

def degree : ℕ := Module.finrank ℂ (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤)

open scoped Classical in
def rhoU : Module.Dual ℂ Q.C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : Q.C.h.root ↦ 0 < (α.1 Q.grading).re), Q.C.rootSystem.root α

open scoped Classical in
def rhoL : Module.Dual ℂ Q.C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : Q.C.h.root ↦ Q.C.rootBase.IsPos α ∧ (α.1 Q.grading).re = 0),
    Q.C.rootSystem.root α

def shiftedPairing (lam : Module.Dual ℂ Q.C.h) (β : Q.RadicalRoot) : ℝ :=
  ((lam + Q.rhoU) (Q.C.rootSystem.coroot β.val)).re

private def cartanCharacter (lam : Module.Dual ℂ Q.C.h) : Q.C.h →ₗ⁅ℂ⁆ ℂ :=
  { (lam + Q.rhoL) with
    map_lie' := by
      intro X Y
      change (lam + Q.rhoL) ⁅X, Y⁆ = ⁅(lam + Q.rhoL) X, (lam + Q.rhoL) Y⁆
      rw [LieModule.IsTrivial.trivial, map_zero]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

/-- The normalized Levi parameter, including its central coordinate.
The opposite Cartan projection is characterized by the positive-root
PBW congruence in the Levi enveloping algebra. -/
def HasLeviInfinitesimalCharacter (Z : PairModule.{w} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) : Prop :=
  let U := UniversalEnvelopingAlgebra ℂ Q.l
  let i : UniversalEnvelopingAlgebra ℂ Q.C.h →ₐ[ℂ] U :=
    UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (LieSubalgebra.inclusion Q.cartan_le_levi))
  let nPlus := (positiveRootSubalgebra Q.C.h Q.C.positiveElement).comap Q.l.incl
  ∃ p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ Q.C.h,
    (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ Submodule.span ℂ
      {t : U | ∃ (Y : nPlus) (v : U), t = UniversalEnvelopingAlgebra.ι ℂ (Y : Q.l) * v}) ∧
    HasInfinitesimalCharacter Z.action ((UniversalEnvelopingAlgebra.lift ℂ (Q.cartanCharacter lam)).comp p)

/-- The character of the determinant line of the nilradical. -/
def determinantCharacter : B := by
  classical
  let _ := Q.radicalCoaction
  exact Matrix.det (TauCeti.Comodule.coefficientMatrix (C := B) (Module.finBasis ℂ Q.u))

theorem determinantCharacter_groupLike : IsGroupLikeElem ℂ Q.determinantCharacter := by
  classical
  let _ := Q.radicalCoaction
  exact TauCeti.Comodule.isGroupLikeElem_det_coefficientMatrix (Module.finBasis ℂ Q.u)

/-- Inflation to the parabolic and twisting by its nilradical determinant.
The differential of the determinant is the trace of the radical action. -/
def IsNormalizedInflation (Z : PairModule.{w} Q.leviPair)
    (Zsharp : PairModule.{w} Q.parabolicPair) : Prop :=
  ∃ e : Z.V ≃ₗ[ℂ] Zsharp.V,
    (∀ Y v, Zsharp.action Y (e v) =
      e (Z.action (Q.projection Y) v + LinearMap.trace ℂ Q.u (Q.radicalAction Y) • v)) ∧
    Zsharp.coact.comp e.toLinearMap =
      (TensorProduct.map e.toLinearMap
        ((LinearMap.mul ℂ B).flip Q.determinantCharacter)).comp Z.coact

/-- Normalized cohomological induction in degree `j`. The definition
requires the right adjoints and the derived complex on the actual modules. -/
def IsCohomologicallyInduced (j : ℕ) (Z : PairModule.{w} Q.leviPair)
    (X : PairModule.{w} P.algebraicPair) : Prop :=
  ∃ (Zsharp : PairModule.{w} Q.parabolicPair) (M : PairModule.{w} Q.ambientPair),
    Q.IsNormalizedInflation Z Zsharp ∧
      PairModule.IsCoinduced Q.q.incl Zsharp M ∧
      PairModule.IsDerivedZuckerman Q.restriction.toCoalgHom.toLinearMap j M X

end ProperThetaStableParabolic

namespace PairModule

variable {D g : Type*} [CommRing D] [Bialgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair D g} (X : PairModule.{w} P)

def IsHarishChandra : Prop :=
  (letI := Module.compHom X.V (UniversalEnvelopingAlgebra.lift ℂ X.action).toRingHom
   Module.Finite (UniversalEnvelopingAlgebra ℂ g) X.V) ∧
  (letI := X.coaction
   ∀ (m : ℕ) (τ : TauCeti.Comodule ℂ D (Fin m → ℂ)),
     letI := τ
     (Nontrivial (Fin m → ℂ) ∧ ∀ S : TauCeti.Subcomodule ℂ D (Fin m → ℂ), S = ⊥ ∨ S = ⊤) →
     Module.Finite ℂ (TauCeti.Comodule.Hom ℂ D (Fin m → ℂ) X.V))

def IsIrreducible : Prop :=
  letI := X.coaction
  Nontrivial X.V ∧ ∀ S : TauCeti.Subcomodule ℂ D X.V,
    (∀ Y v, v ∈ S → X.action Y v ∈ S) → S = ⊥ ∨ S = ⊤

end PairModule

namespace HCModule

variable {P : CartanPair A₀ g₀} {V : Type w} [AddCommGroup V] [Module ℂ V] (X : HCModule P V)

/-- A proper weakly good realization includes an irreducible Harish--Chandra
module on the Levi and the identification of this very module `X` with the
cohomology in the middle degree. -/
private def HasProperRangeRealization
    (inRange : ∀ {ι : Type g}, (ι → ℝ) → Prop) : Prop :=
  ∃ (B : Type a) (hB : CommRing B) (hHopf : @HopfAlgebra ℂ B _ hB.toSemiring),
    letI := hB
    letI := hHopf
    ∃ (Q : ProperThetaStableParabolic P B) (Z : PairModule.{w} Q.leviPair)
      (lam : Module.Dual ℂ Q.C.h),
      Z.IsHarishChandra ∧ Z.IsIrreducible ∧ Q.HasLeviInfinitesimalCharacter Z lam ∧
      inRange (Q.shiftedPairing lam) ∧
      Q.IsCohomologicallyInduced Q.degree Z X.toPairModule

/-- Weakly good range allows zero shifted coroot pairings. -/
def HasProperWeaklyGoodRangeRealization : Prop :=
  X.HasProperRangeRealization @InWeaklyGoodRange

/-- Good range requires every shifted coroot pairing to be strictly positive. -/
def HasProperGoodRangeRealization : Prop :=
  X.HasProperRangeRealization (fun pairing ↦ ∀ β, 0 < pairing β)

theorem HasProperGoodRangeRealization.weaklyGood
    (h : X.HasProperGoodRangeRealization) : X.HasProperWeaklyGoodRangeRealization := by
  obtain ⟨B, hB, hHopf, Q, Z, lam, hHC, hirr, hχ, hpos, hind⟩ := h
  exact ⟨B, hB, hHopf, Q, Z, lam, hHC, hirr, hχ, inWeaklyGoodRange_of_goodRange hpos, hind⟩

end HCModule
end ClassicalFPP
