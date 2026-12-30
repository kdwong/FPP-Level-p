import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.LinearFibre
import AlgebraicFPP.Symplectic.SymplecticFibre
import ClassicalFPP.SplitDiscreteSeries
import ClassicalFPP.SectionFourLemma47CompactKernel

/-! The compact multiplicities of the three classes of split inducing coefficients. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a

/-- A compact coordinate equivalence identifies all complex points. -/
private theorem lift_compact_point
    {A C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
    (e : A ≃ₐc[ℂ] C) (q : A →ₐ[ℂ] ℂ) :
    ∃ p : C →ₐ[ℂ] ℂ, p.comp e.toBialgHom.toAlgHom = q := by
  refine ⟨q.comp e.symm.toBialgHom.toAlgHom, ?_⟩
  exact AlgHom.ext fun a ↦ congrArg q (e.symm_apply_apply a)

/-- The same signed partition determines the full compact group, even
when the two parabolics carry different orderings of the blocks. -/
theorem associatedFibre_admissible {x d : Fin n → ℝ}
    (same : ∀ i j, w x i = w x j ↔ w d i = w d j)
    (f : B x →ₐc[ℂ] B d) (hf : f.comp (r x) = r d)
    {Z : Representations.{0} (L x)}
    (hZ : Admissible (fun p ↦ atPoint p Z.coaction)) :
    Admissible (fun p ↦ atPoint p
      ((lemma47AssociatedLeviTransport x d same f hf).obj Z).coaction) := by
  obtain ⟨e, he⟩ := exists_lemma47SplitCompactEquiv_of_same_blocks x d same
  have hfe : f = e.toBialgHom := by
    refine DFunLike.ext _ _ fun a ↦ ?_
    obtain ⟨b, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective x a
    exact DFunLike.congr_fun (hf.trans he.symm) b
  let E := lemma47AssociatedLeviFibre x d same f hf Z
  refine hZ.of_inclusion _ E.toLinearMap E.injective ?_
  intro q
  obtain ⟨p, hp⟩ := lift_compact_point e q
  have hq : p.comp f.toAlgHom = q := by rw [hfe, hp]
  refine ⟨p, fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := E.symm.surjective v
  have h := lemma47AssociatedLevi_atPoint x d same f hf Z p u
  rw [hq] at h
  change E.symm _ = atPoint _ _ (E.symm u) at h
  change E (atPoint p _ (E.symm u)) = atPoint q Z.coaction (E (E.symm u))
  rw [← h, E.apply_symm_apply, E.apply_symm_apply]

/-- Admissibility is preserved by both changes of coordinates in the
definition of a linear discrete series. -/
theorem LinearDiscreteSeriesPresentation.admissible
    {d : Fin n → ℝ} {Z : Representations.{0} (L d)}
    (h : LinearDiscreteSeriesPresentation d Z) :
    Admissible (fun p ↦ atPoint p Z.coaction) := by
  cases h with
  | @ofTensor O _ _ g _ _ M inst J _ _ F _ _ C k hk χ hχ V hv x same
      e j _ _ hinc hadj hB f hf iso =>
    have hV := linearLevi_discrete_admissible C k (fun i ↦ Nat.lt_of_lt_of_le (by decide : 0 < 2) (hk i))
      χ hχ V hv
    have hpts := of_comodule inst.separates V.coaction hV
    refine of_iso iso (associatedFibre_admissible same f hf ?_)
    refine hpts.of_inclusion _ (LinearMap.id : V.V →ₗ[ℂ] V.V) Function.injective_id ?_
    intro q
    obtain ⟨p, hp⟩ := lift_compact_point e q
    refine ⟨p, fun v ↦ ?_⟩
    rw [pairCoordinateTransport_coaction, pairCoordinate_corestrict_atPoint, hp] <;> rfl

theorem DiscreteSplitFibre.admissible
    {d : Fin n → ℝ} {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
    {Q : GKCoordinates C h} [Q.Presentation]
    {ρ : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] C}
    {j : l d →ₗ⁅ℂ⁆ h} {Z : Representations.{0} Q}
    (hZ : DiscreteSplitFibre d Q ρ j Z) :
    Admissible (fun p ↦ atPoint p Z.coaction) := by
  induction hZ with
  | minimal hd χ =>
    let T := zeroFineSignModule (zeroSignCartanPair n) χ
    let : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ ℂ)
    intro V _ _ _ A
    change FiniteDimensional ℂ (maps A (fun p ↦ atPoint p T.coaction))
    infer_instance
  | linear Z h => exact h.admissible
  | @symplectic m R j b e g hg hi A hA a k hk hk₂ H irr hu z hz scalar lower =>
    exact splitInducingCoefficient_admissible e g hg hi a k hk
      (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
      (ABPTV.inCoordinates_hc (splitSymplecticPresentation m) H)
  | associated same f hf h ih => exact associatedFibre_admissible same f hf ih

/-- All discrete inducing coefficients have finite rational compact
multiplicities, with no regularity assumption on their inducing exponents. -/
theorem DiscreteSplitFibre.compactAdmissible
    {d : Fin n → ℝ} {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
    {Q : GKCoordinates C h} [Q.Presentation]
    {ρ : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] C}
    {j : l d →ₗ⁅ℂ⁆ h} {Z : Representations.{0} Q}
    (hZ : DiscreteSplitFibre d Q ρ j Z) : Z.CompactAdmissible :=
  fun _ _ _ _ c ↦ comodule_of_admissible Z.coaction hZ.admissible c

end ClassicalFPP.SectionFour
