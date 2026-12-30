import AlgebraicFPP.UnitaryAssociativeDeterminant
import AlgebraicFPP.UnitaryLowerBalanced
import AlgebraicFPP.UnitaryOrientationInduction

/-! The determinant of the lowering units as an element of the Levi enveloping algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

/-- The image of the Levi enveloping algebra in the ambient one. -/
abbrev leviToAmbient : Uₗ →ₐ[ℂ] Uₐ :=
  UniversalEnvelopingAlgebra.lift ℂ ((ιₐ).comp Q.levi.incl)

@[simp] theorem leviToAmbient_ι (x : Q.levi) :
    Q.leviToAmbient (ιₗ x) = ιₐ x.val :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ ((ιₐ).comp Q.levi.incl) x

/-- The entries of the lowering determinant in the enveloping
algebra of the Levi. -/
abbrev loweringEntries (s : ℂ) (i j : Fin r) : Uₗ :=
  ιₗ (Q.definiteUnit k (-s) s i j)

theorem exists_lowering_determinant {s : ℂ} (hs : s*s = 1) :
    ∃ a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))),
      IsDeterminant (Q.loweringEntries k s) a := by
  let ρ := (Algebra.lmul ℂ (Uₗ)).toLieHom.comp (ιₗ)
  exact exists_determinant _ (Q.definiteUnit_relations k ρ hs).commute

/-- Evaluation of the fixed enveloping element on an angular line. -/
theorem lowering_evaluation (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1) {a : Uₗ}
    (ha : IsDeterminant (Q.loweringEntries k s) a)
    {b : Fin d.length → Bool} (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {v : V}
    (hv : Q.AngularVector b ρ v) (f : V →ₗ[ℂ] ℂ) (hf : Q.BorelEvaluation ρ f) :
    f (UniversalEnvelopingAlgebra.lift ℂ ρ a v) =
      (∏ i, ((d.block k).exponent i : ℂ)) * f v := by
  obtain ⟨S,_,_,ψ,N,he,hN⟩ := ha.map (UniversalEnvelopingAlgebra.lift ℂ ρ)
  simp only [loweringEntries,UniversalEnvelopingAlgebra.lift_ι_apply] at he
  have hp := Q.definite_scalar k hv hs
  rw [ho] at hp
  rw [← hN]
  refine (Q.definiteUnit_relations k ρ hs).det_evaluation ψ N he hp f
    (fun i ↦ ((d.block k).exponent i : ℂ)) ?_
  intro i j hij w
  let X := Q.definiteUnit k (-s) s i j + Q.definiteUnit k s s i j
  let Y : Q.borel := ⟨X.val,Q.triangular_definite k s i j hij⟩
  rw [← map_add,hf X Y rfl,Q.triangular_differential k hb s i j Y rfl]
  split <;> simp

/-- Positive exponents make the determinant nonzero on every
nonzero vector of the indicated angular character. -/
theorem lowering_nonzero (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    {s : ℂ} (hs : s*s = 1) {a : Uₗ}
    (ha : IsDeterminant (Q.loweringEntries k s) a)
    {b : Fin d.length → Bool} (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    (hx : ∀ i, 0 < (d.block k).exponent i)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {v : Z.V} (hn : v ≠ 0) (hv : Q.AngularVector b Z.action v) :
    UniversalEnvelopingAlgebra.lift ℂ Z.action a v ≠ 0 := by
  obtain ⟨f,hf,_,hg⟩ := Q.principal_angular_evaluation Z hZ
  have hp : (∏ i, ((d.block k).exponent i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx i).ne'
  intro e
  have h := Q.lowering_evaluation k (balanced d k hd hk) hs ha ho hv f hf
  rw [e,map_zero] at h
  exact (mul_ne_zero hp (hg b (d.orient_valid hd b) v hn hv)) h.symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
