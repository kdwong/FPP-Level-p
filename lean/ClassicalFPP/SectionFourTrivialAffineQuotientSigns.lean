import ClassicalFPP.SectionFourTrivialDetectedAffineFamily
import ClassicalFPP.SectionFourTrivialPrescribedStandardEndpoints
import ClassicalFPP.SectionFourTrivialPrescribedDeformationData
import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionThreeAlgebraicForwardCocycle
import ClassicalFPP.SectionFourTrivialDetectionWithAmbientStrip
import ClassicalFPP.SectionThreeAlgebraicStandardQuotientSigns
import ClassicalFPP.SectionFourTrivialFirstLevel
import ClassicalFPP.SectionFourTrivialAlgebraicQuotientForm
import ClassicalFPP.SectionFourTrivialCoefficientCartanInvolution
import ClassicalFPP.SectionFourTrivialPrescribedOppositePairing
import ClassicalFPP.SectionFourTrivialInducingPositiveForm
import ClassicalFPP.SectionFourTrivialPrescribedIntermediate
import ClassicalFPP.SectionFourOriginalHighestDominance
import ClassicalFPP.SectionFourTrivialPrescribedWallParameters
import ClassicalFPP.SectionFourTrivialIsotypicDimensionFromMultiplicity
import ClassicalFPP.ExactCompactMultiplicities

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "J" => Lemma47SplitBlock R l b
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "Cℂ" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "ρ" c => ((pointRepresentation c).comp κ)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)


local notation "SympConj" => originalSymplecticPairConjugation rank

set_option maxHeartbeats 1500000 in
/-- Transfer the detected affine family to the actual source of the
quotient map using equality of the standard modules at every parameter. -/
theorem quotient_signs_of_detected_affine_family
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {Y₀ : Representations.{0} (P).pairCoordinates} {Y : ℂ → Representations.{0} (P).pairCoordinates}
    {ev₀ : Y₀.V →ₗ[ℂ] W} {ev : ∀ v, (Y v).V →ₗ[ℂ] W}
    (δ γ : CompactType C)
    (hfamily : PrescribedDetectedAffineFamily (r := r) Y₀ Y ev₀ ev δ γ)
    (hm₀ : Module.finrank ℂ (IntertwiningMap (ρ δ.action) (ρ Y₀.coaction)) = 1)
    (S : Ray → Representations.{0} (P).pairCoordinates)
    (hS : ∀ v, S v = Y (v.val : ℂ))
    (Q : Ray → Representations.{0} (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible) (hlowest : ∀ v, δ.Occurs (Q v).coaction)
    (q : ∀ v, S v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (B : ∀ v, (Q v).InvariantHermitianForm SympConj)
    (hB : ∀ v, (B v).toForm.Nondegenerate)
    (hpositive : ∀ v (u : δ.isotypic (S v).coaction), u ≠ 0 →
      let z := Representations.linearMap (q v) u.val
      0 < ((B v).toForm z z).re)
    (D : ℕ) (hdim : ∀ v, FiniteDimensional ℂ (γ.isotypic (Q v).coaction) ∧
      Module.finrank ℂ (γ.isotypic (Q v).coaction) = D) :
    ∃ u : δ.isotypic (Q zeroRay).coaction, ∃ v : γ.isotypic (Q zeroRay).coaction,
      0 < ((B zeroRay).toForm u.val u.val).re ∧ ((B zeroRay).toForm v.val v.val).re < 0 := by
  have hSY : S = fun v ↦ Y (v.val : ℂ) := funext hS
  subst S
  obtain ⟨F₀, Δ, H₀, hco, _, hAction, hs, hp₀, hInv, hSym, X, u, v, hdet⟩ := hfamily
  let hκ := compactOriginalRealPoints_separating_family rank
  obtain ⟨bδ, hsδ, hpδ, hiδ⟩ := exists_originalCompactInvariantPositiveForm δ.action
  obtain ⟨bγ, hsγ, hpγ, hiγ⟩ := exists_originalCompactInvariantPositiveForm γ.action
  have hpos (v : Ray) (a : δ.isotypic Y₀.coaction) (ha : a ≠ 0) :
      let z := Representations.linearMap (q v) (F₀ (v.val : ℂ) a.val)
      0 < ((B v).toForm z z).re := by
    let f := F₀ (v.val : ℂ)
    have hf : f a.val ∈ δ.isotypic (Y (v.val : ℂ)).coaction :=
      δ.map_mem_isotypic f.toLinearMap (hco (v.val : ℂ)).symm a.property
    exact hpositive v ⟨f a.val, hf⟩
      (fun h ↦ ha (Subtype.ext (f.injective
        ((congrArg Subtype.val h).trans f.map_zero.symm))))
  have hreal (k : K) : (SympConj).coordinate.point (κ k) = κ k :=
    complexificationConjugation_fixed_realPoint k.ofConv
  have hconj (Y : g₀) : (SympConj).lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y := by
    change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) = _
    rw [complexificationConjugation_tmul, map_one]
  let u₀ : δ.isotypic Y₀.coaction :=
    ⟨u.val, (compactType_isotypic_eq_point_isotypic κ hκ δ Y₀.coaction).symm ▸ u.property⟩
  let v₀ : γ.isotypic Y₀.coaction :=
    ⟨v.val, (compactType_isotypic_eq_point_isotypic κ hκ γ Y₀.coaction).symm ▸ v.property⟩
  obtain ⟨u', v', hp', hn'⟩ := SectionThree.algebraic_standardQuotient_signs κ hκ hreal hconj
    (originalCompact_isLinearlyReductive_algebraic rank) Y₀ (fun v ↦ Y (v.val : ℂ)) Q
    (fun v ↦ F₀ (v.val : ℂ)) (fun v ↦ hco (v.val : ℂ)) Δ
    (fun v ↦ hAction (v.val : ℂ)) q hq hQ δ γ hlowest hm₀ H₀ hs hp₀ hInv
    bδ hsδ hpδ hiδ bγ hsγ hpγ hiγ B hB hpos X u₀ v₀ (hSym X) hdet D hdim
  exact ⟨u', v', hp', hn'⟩

end ClassicalFPP.SectionFour
