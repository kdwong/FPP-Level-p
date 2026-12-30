import ClassicalFPP.SectionEightDeterminantSeriesInduction
import ClassicalFPP.SectionEightGradedLineScalar
import ClassicalFPP.RationalVectorStabilizerHopf

/-! Comparison of stabilizer scalars before passage to a simple constituent. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule Langlands.HarishChandra

private theorem stabilizer_lift_of_fixed
    {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (d : TauCeti.Comodule ℂ B V) (H : V) (k : B →ₐ[ℂ] ℂ) (hk : atPoint k d H = H) :
    ∃ p : rationalStabilizerCoordinate d H →ₐ[ℂ] ℂ,
      p.comp (rationalStabilizerRestriction d H).toAlgHom = k := by
  let u := rationalStabilizerRestriction d H
  have hs : Function.Surjective u := rationalStabilizerRestriction_surjective d H
  have hker : RingHom.ker u.toAlgHom.toRingHom ≤ RingHom.ker k.toRingHom := by
    rw [rationalStabilizerRestriction_kernel,rationalStabilizerIdeal_le_ker_iff_atPoint]
    exact hk
  exact ⟨u.toAlgHom.liftOfSurjective hs k hker,AlgHom.liftOfSurjective_comp _ hs _ hker⟩

namespace DiagonalChamber
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  {C : StarCoordinates D n} {z : Fin n → ℝ} (T : DiagonalChamber C z)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (hd : n = 2*r + δ) (hδ : δ ≤ 1)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)
  (hk : ∀ Y : P.k, ⁅C.splitElement hd,Y.val⁆ = 0 →
    Y.val ∈ N.parabolicData.ambientPair.inclusion.range)
  (hB : AlgebraicPointsSeparate B) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (γ : PairCharacter L)
open CartanPair WithConv
local notation "S" a:arg => CategoryTheory.Functor.obj (N.parameterFunctor a P.preservesBracket) γ.line

include T hδ hp hk hB hA in
theorem graded_scalar_eq (χ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) {μ τ : CompactType A}
    (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (p : B →ₐ[ℂ] ℂ)
    (ep : p.comp N.parabolicData.compact.coordinate.toAlgHom = k)
    (a b : ℂ) (ha : ∀ v, atPoint k μ.action v = a • v)
    (hb : ∀ v, atPoint k τ.action v = b • v)
    (ho : μ.Occurs (S χ).coaction) (hτ : τ.Occurs (S χ).coaction) : b = a := by
  subst k
  exact (T.graded_line_scalar N hd hδ hp hk hB hA γ χ hχ hτ (toConv p) b hb).trans
    (T.graded_line_scalar N hd hδ hp hk hB hA γ χ hχ ho (toConv p) a ha).symm

end DiagonalChamber

namespace StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u₀" => rationalStabilizerRestriction P.adjoint H
local notation "L₀" => splitLevi P H
local notation "h₁" => C.real_splitElement hd hr
local notation "h₂" => C.splitElement_theta hd
local notation "N" => splitInduction P H K hP h₁ h₂
local notation "Q" => OrdinaryInduction.NormalizedData.parabolicData (N)
local notation "p₀" => (fun a : (B) →ₐ[ℂ] ℂ ↦ a)
local notation "A₁" => ℂ ⊗[ℝ] A
variable {μ : CompactType A} {t : ℤ} {x : Fin (r+1) → ℝ}
  {S : Representations.{0} P.pairCoordinates}

include T hδ in
/-- Two compact types of the normalized series have the same scalar
on any element of the stabilizer acting by scalars on both. -/
theorem determinant_series_scalar (hS : C.IsDeterminantSeries hd K hP hr t x μ S)
    {τ : CompactType A} (ho : μ.Occurs S.coaction) (hτ : τ.Occurs S.coaction)
    (k : WithConv ((A₁) →ₐ[ℂ] ℂ)) (hk : atPoint k.ofConv P.adjoint (H) = H)
    (a b : ℂ) (ha : ∀ v, atPoint k.ofConv μ.action v = a • v)
    (hb : ∀ v, atPoint k.ofConv τ.action v = b • v) : b = a := by
  letI := splitLeviPresentation P H K hP h₁
  obtain ⟨γ,χ,_,_,rfl,hχ,_,_,_,_⟩ := hS
  obtain ⟨p,hp⟩ := stabilizer_lift_of_fixed P.adjoint (H) k.ofConv hk
  exact T.graded_scalar_eq (N) hd hδ (parabolic P H K hP h₁ h₂)
    (compact_inclusion P H K hP h₁ h₂) (stabilizer_separates P H) K.algebraicPoints
    γ χ hχ (μ := μ) (τ := τ) k.ofConv p hp a b ha hb ho hτ

end StarCoordinates

end ClassicalFPP.SectionEight
