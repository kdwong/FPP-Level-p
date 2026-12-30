import AlgebraicFPP.UnitaryBlockTraceCoordinates
import AlgebraicFPP.UnitaryBorelAdjointTrace
import AlgebraicFPP.Symplectic.OppositeDifferential
import AlgebraicFPP.Symplectic.BlockEvaluation
import AlgebraicFPP.Symplectic.NormalizedCoefficient
import AlgebraicFPP.InducedSeparatingEvaluation

/-! The scalar evaluation and its infinitesimal trace at split exponent zero. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "J" => LieSubalgebra.inclusion Q.borel_le
local notation "q₀" => LieHom.range (J)
local notation "Γ" => Q.blockRealForm

/-- The contribution of the compact inducing character cancels
between the two conjugate differentials. -/
theorem inducing_sum (x y : Q.borel) (hy : F.conjugation.lie x.val = y.val) :
    conj (Q.inducingDifferential y) + Q.inducingDifferential x =
      ∑ i, 2 * ((d.splitExponent (Q.order i) : ℂ) + d.splitRho (Q.order i)) *
        Q.splitCoordinates x.val i i := by
  have h := Q.reflected_differential (F.conjugation.lie x.val)
  rw [F.conjugation.involutive,hy] at h
  change _ = conj (Q.inducingDifferential y) at h
  rw [← h,inducingDifferential,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d.dualSlot_content,d.dualSlot_exponent,d.dualSlot_rho]
  change _ * Q.splitLie x.val i i + _ * Q.splitLie x.val i i =
    _ * Q.splitLie x.val i i
  push_cast
  ring

/-- At split exponent zero the inducing line supplies exactly the
infinitesimal divergence of the compact realization. -/
theorem inducing_trace_zero [FiniteDimensional ℂ g]
    (hzero : ∀ i, d.splitExponent i = 0)
    (X : q₀) (x y : Q.borel)
    (hx : (J) x = X.val) (hy : (J) y = (Γ).lie X.val) :
    conj (Q.inducingDifferential y) + Q.inducingDifferential x =
      LinearMap.trace ℂ (q₀) (LieAlgebra.ad ℂ (q₀) X) := by
  have he : F.conjugation.lie x.val = y.val :=
    (congrArg F.conjugation.lie (show x.val = X.val.val from congrArg Subtype.val hx)).trans
      (congrArg Subtype.val hy.symm)
  rw [Q.inducing_sum x y he,Q.borel_ad_trace,
    show x.val = X.val.val from congrArg Subtype.val hx]
  simp only [hzero,Complex.ofReal_zero,zero_add]

/-- A scalar evaluation which is equivariant on the Borel and
whose compact translates separate the full principal series. -/
theorem principal_scalar_evaluation (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    ∃ f : Module.Dual ℂ Z.V,
      (∀ x v, f (Z.action ((J) x) v) = Q.inducingDifferential x * f v) ∧
      ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0 := by
  obtain ⟨W,M,e,hW,hM,he⟩ := hZ
  obtain ⟨b,ha,hb⟩ := separating_induced_evaluation Q.splitCompactRestriction
    (J) Q.borel_compact_span hM (Z := Z) (e := e) he
  obtain ⟨a⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hW.1
  let f := a.symm.toLinearMap.comp b
  refine ⟨f,?_,fun v hv ↦ hb v fun k ↦ a.symm.injective ((hv k).trans (map_zero _).symm)⟩
  intro x v
  change a.symm (b (Z.action ((J) x) v)) = _
  rw [ha,hW.2.1,map_smul,smul_eq_mul] <;> rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
