import ClassicalFPP.NilradicalInvariantCentralAction
import ClassicalFPP.ParabolicRationalNormalization
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.RightCohomologicalSubquotientCharacter

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  (d : TauCeti.Comodule ℂ A g) (hd : EnvelopingCoaction.PreservesBracket d)

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The subalgebra of enveloping elements fixed by the rational adjoint
coaction of the compact group. -/
def fixedEnvelopingSubalgebra : Subalgebra ℂ (U g) where
  carrier := {z | (EnvelopingCoaction.comodule d hd).coact z = z ⊗ₜ[ℂ] (1 : A)}
  mul_mem' := by
    intro x y hx hy
    change EnvelopingCoaction.algebraMap d hd (x * y) = _
    rw [map_mul]
    change (EnvelopingCoaction.comodule d hd).coact x *
      (EnvelopingCoaction.comodule d hd).coact y = _
    rw [hx, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  add_mem' := by
    intro x y hx hy
    change (EnvelopingCoaction.comodule d hd).coact (x + y) = _
    rw [map_add, hx, hy, TensorProduct.add_tmul]
  algebraMap_mem' := by
    intro c
    change EnvelopingCoaction.algebraMap d hd (algebraMap ℂ (U g) c) = _
    rw [(EnvelopingCoaction.algebraMap d hd).commutes]
    rfl

end ClassicalFPP

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "s" => envelopingAntipode
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation "M" => fixedEnvelopingSubalgebra Q.leviPair.adjoint Q.levi_preservesBracket

/-- The relative projection appropriate to positive nilradical
cohomology, defined by reversing the PBW order with the antipode. -/
def invariantEnvelopingProjection : U 𝔤 →ₗ[ℂ] U Q.l :=
  (s).comp (Q.envelopingProjection.comp s)

theorem invariantEnvelopingProjection_apply (a : U 𝔤) :
    Q.invariantEnvelopingProjection a = s (Q.envelopingProjection (s a)) := rfl

private theorem antipode_commutator_ι {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (x : h) (a : U h) : s (ι x * a - a * ι x) = ι x * s a - s a * ι x := by
  rw [map_sub, envelopingAntipode_mul, envelopingAntipode_mul, envelopingAntipode_ι,
    mul_neg, neg_mul, neg_sub_neg]

private theorem antipode_commutes_with_ι {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (x : h) (a : U h) (ha : Commute (ι x) a) : Commute (ι x) (s a) := by
  apply sub_eq_zero.mp
  rw [← antipode_commutator_ι, sub_eq_zero.mpr ha.eq, map_zero]

/-- The projection has the defining congruence for nilradical invariants
on the whole grading centralizer. -/
theorem sub_invariantEnvelopingProjection_mem (a : U 𝔤)
    (ha : Commute (ι (Q.grading : 𝔤)) a) :
    a - inc Q.l.incl (Q.invariantEnvelopingProjection a) ∈
      Submodule.span ℂ {b : U 𝔤 | ∃ (x : Q.u) (w : U 𝔤), b = w * ι (x : 𝔤)} := by
  have h := envelopingAntipode_mem_right_nilpotent Q.u
    (ParabolicPBW.gradingCentralizer_projection_congruence Q (s a)
      (antipode_commutes_with_ι (Q.grading : 𝔤) a ha))
  rw [map_sub, envelopingAntipode_involutive, envelopingAntipode_natural] at h
  exact h

theorem fixedEnveloping_commutes_tangent (a : K)
    (t : AlgebraicGroupLieAlgebra ℂ A) : Commute (ι (P.inclusion t)) a.val := by
  have h := EnvelopingCoaction.differential_adjoint P.adjoint P.preservesBracket
    t (P.inclusion t) (P.adjoint_differential t) a.val
  change LinearMap.tensorComponent (tangentFunctional A t)
    ((EnvelopingCoaction.comodule P.adjoint P.preservesBracket).coact a.val) = _ at h
  have h1 : tangentFunctional A t 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (t.val 1) = 0
    rw [t.val.map_one_eq_zero, map_zero]
  rw [show (EnvelopingCoaction.comodule P.adjoint P.preservesBracket).coact a.val =
      a.val ⊗ₜ[ℂ] (1 : A) from a.property, LinearMap.tensorComponent_tmul, h1, zero_smul] at h
  exact sub_eq_zero.mp h.symm

theorem fixedEnveloping_commutes_grading (hA : AlgebraicPointsSeparate A) (a : K) :
    Commute (ι (Q.grading : 𝔤)) a.val := by
  obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading hA
  rw [← ht, show Q.ambientPair.inclusion t = P.inclusion (Q.compactInclusion t) from
    DFunLike.congr_fun Q.ambient_inclusion t]
  exact fixedEnveloping_commutes_tangent a (Q.compactInclusion t)

/-- The invariant projection commutes with each Levi commutator. -/
theorem invariantEnvelopingProjection_commutator (x : Q.l) (a : U 𝔤) :
    Q.invariantEnvelopingProjection (ι (x : 𝔤) * a - a * ι (x : 𝔤)) =
      ι x * Q.invariantEnvelopingProjection a - Q.invariantEnvelopingProjection a * ι x := by
  rw [invariantEnvelopingProjection_apply, antipode_commutator_ι,
    ParabolicPBW.projection_commutator_levi, antipode_commutator_ι, invariantEnvelopingProjection_apply]

include Q in
/-- The tangent Lie algebra of the compact Levi is finite dimensional
because its inclusion into the ambient compact tangent algebra is injective. -/
theorem compactLeviTangent_finiteDimensional :
    FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact
    Module.Finite.of_injective Q.compactInclusion.toLinearMap
      (fun t w h ↦ tangentFunctional_injective (by
        ext b
        obtain ⟨a, rfl⟩ := Q.restriction_surjective b
        have ht := LinearMap.congr_fun (Q.compact_differential t) a
        have hw := LinearMap.congr_fun (Q.compact_differential w) a
        exact ht.symm.trans ((congrArg (fun p ↦ tangentFunctional A p a) h).trans hw)))

/-- The compact-invariant enveloping algebra maps to the corresponding
compact-invariant enveloping algebra of the Levi. -/
def fixedEnvelopingProjectionHom
    (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) : K →ₐ[ℂ] M := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Q.compactLeviTangent_finiteDimensional
  let π := Q.envelopingProjection
  have hfixed (a : K) : π a.val ∈ M := by
    apply coaction_eq_tmul_one_of_tangent_zero hB hconn
    intro t
    have h := EnvelopingCoaction.differential_adjoint Q.leviPair.adjoint Q.levi_preservesBracket
      t (Q.leviPair.inclusion t) (Q.levi_adjoint_differential t) (π a.val)
    change LinearMap.tensorComponent (tangentFunctional B t)
      ((EnvelopingCoaction.comodule Q.leviPair.adjoint Q.levi_preservesBracket).coact (π a.val)) = _ at h
    rw [h, ← ParabolicPBW.projection_commutator_levi]
    have hx : ((Q.leviPair.inclusion t : Q.l) : 𝔤) = P.inclusion (Q.compactInclusion t) :=
      (DFunLike.congr_fun Q.levi_inclusion t).trans (DFunLike.congr_fun Q.ambient_inclusion t)
    rw [hx, (fixedEnveloping_commutes_tangent a (Q.compactInclusion t)).eq, sub_self, map_zero]
  refine
    { toFun := fun a ↦ ⟨π a.val, hfixed a⟩
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a b ↦ Subtype.ext (map_add π a.val b.val)
      map_one' := Subtype.ext ?_
      map_mul' := fun a b ↦ Subtype.ext ?_
      commutes' := fun c ↦ Subtype.ext ?_ }
  · exact ParabolicPBW.projection_one _ _
  · exact ParabolicPBW.gradingCentralizer_projection_mul Q _ _
      (Q.fixedEnveloping_commutes_grading hA a)
  · change π (algebraMap ℂ (U 𝔤) c) = algebraMap ℂ (U Q.l) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
    congr 1
    exact ParabolicPBW.projection_one _ _

/-- Translation by the differential of the determinant of the positive
nilradical. The positive sign compensates for the action on its top
exterior dual in cohomology. -/
def envelopingDeterminantTranslation : U Q.l →ₐ[ℂ] U Q.l :=
  ρ
    { toLinearMap := (ι : Q.l →ₗ⁅ℂ⁆ U Q.l).toLinearMap +
        (Algebra.linearMap ℂ (U Q.l)).comp Q.determinantTrace
      map_lie' := fun {x y} ↦ by
        have htrace : Q.determinantTrace ⁅x, y⁆ = 0 := by
          change LinearMap.trace ℂ Q.u
            ((Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le_parabolic)) ⁅x, y⁆) = 0
          rw [LieHom.map_lie, LinearMap.trace_lie]
        change ι ⁅x, y⁆ + algebraMap ℂ (U Q.l) (Q.determinantTrace ⁅x, y⁆) =
          ⁅ι x + algebraMap ℂ (U Q.l) (Q.determinantTrace x),
            ι y + algebraMap ℂ (U Q.l) (Q.determinantTrace y)⁆
        rw [htrace, map_zero, add_zero, LieHom.map_lie]
        simp only [Ring.lie_def, add_mul, mul_add]
        rw [Algebra.commutes (Q.determinantTrace x) (ι y),
          Algebra.commutes (Q.determinantTrace y) (ι x),
          Algebra.commutes (Q.determinantTrace x) (algebraMap ℂ (U Q.l) (Q.determinantTrace y))]
        abel }

@[simp] theorem envelopingDeterminantTranslation_ι (x : Q.l) :
    Q.envelopingDeterminantTranslation (ι x) =
      ι x + algebraMap ℂ (U Q.l) (Q.determinantTrace x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

theorem envelopingDeterminantTranslation_commutator (x : Q.l) (a : U Q.l) :
    Q.envelopingDeterminantTranslation (ι x * a - a * ι x) =
      ι x * Q.envelopingDeterminantTranslation a - Q.envelopingDeterminantTranslation a * ι x := by
  rw [map_sub, map_mul, map_mul, envelopingDeterminantTranslation_ι, add_mul, mul_add,
    Algebra.commutes (Q.determinantTrace x) (Q.envelopingDeterminantTranslation a)]
  abel

/-- The trace translation preserves the compact-invariant Levi subalgebra. -/
def fixedEnvelopingDeterminantTranslation
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    M →ₐ[ℂ] M :=
  (Q.envelopingDeterminantTranslation.comp (M).val).codRestrict M (fun a ↦ by
    apply coaction_eq_tmul_one_of_tangent_zero hB hconn
    intro t
    let x := Q.leviPair.inclusion t
    let d := Q.leviPair.adjoint
    let hd := Q.levi_preservesBracket
    have h := EnvelopingCoaction.differential_adjoint d hd t x
      (Q.levi_adjoint_differential t) (Q.envelopingDeterminantTranslation a.val)
    change LinearMap.tensorComponent (tangentFunctional B t)
      ((EnvelopingCoaction.comodule d hd).coact (Q.envelopingDeterminantTranslation a.val)) = 0
    change LinearMap.tensorComponent (tangentFunctional B t)
      ((EnvelopingCoaction.comodule d hd).coact (Q.envelopingDeterminantTranslation a.val)) = _ at h
    rw [h, ← envelopingDeterminantTranslation_commutator]
    have h₀ := EnvelopingCoaction.differential_adjoint d hd t x
      (Q.levi_adjoint_differential t) a.val
    change LinearMap.tensorComponent (tangentFunctional B t)
      ((EnvelopingCoaction.comodule d hd).coact a.val) = _ at h₀
    have h1 : tangentFunctional B t 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (t.val 1) = 0
      rw [t.val.map_one_eq_zero, map_zero]
    rw [show (EnvelopingCoaction.comodule d hd).coact a.val =
      a.val ⊗ₜ[ℂ] (1 : B) from a.property, LinearMap.tensorComponent_tmul, h1, zero_smul] at h₀
    rw [← h₀, map_zero])

/-- The relative Harish–Chandra map used in the cohomological comparison
of lowest-type multiplicity spaces. -/
def cohomologicalFixedEnvelopingProjection
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) : K →ₐ[ℂ] M :=
  (Q.fixedEnvelopingDeterminantTranslation hB hconn).comp (Q.fixedEnvelopingProjectionHom hA hB hconn)

end ClassicalFPP.ProperThetaStableParabolic

