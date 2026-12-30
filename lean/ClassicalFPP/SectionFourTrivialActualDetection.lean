import ClassicalFPP.SectionFourProposition410
import ClassicalFPP.SectionFourLemma47Formalization
import ClassicalFPP.SectionFourTrivialCompactPicture
import ClassicalFPP.SectionFourTrivialTensorAction

/-! Nonzero detection for the Lie action on the enlarged standard family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem zero_at_identity
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {V : Type} [AddCommGroup V] [Module ℂ V] [dV : TauCeti.Comodule ℂ A V]
    (j : letI := ((N.parameterFunctor χ hP).obj Z).coaction
         Hom ℂ A V ((N.parameterFunctor χ hP).obj Z).V)
    (hz : ∀ v, N.parameterEvaluation hP χ Z (j v) = 0) :
    letI := ((N.parameterFunctor χ hP).obj Z).coaction
    j.toLinearMap = 0 :=
  N.parameterEvaluation_compactMap_eq_zero hP χ Z hspan j hz

variable {r m R l b : ℕ}

local notation "rank" => r + 1
local notation "J" => Lemma47SplitBlock R l b
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "K" => originalSymplecticCartanPair rank
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "B" => symmetricMatrices (Fin rank)
local notation "Vec" δ => (Fin (δ).dim → ℂ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
  (d : Lemma47SplitBlock R l b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => @lemma47SplitAxis rank (Fin m) J I e d
local notation "N" => lemma47SplitNormalizedData (n := rank) w
local notation "χ" t => lemma47SplitDeterminantParameters (n := rank) w d t
local notation "Std" t => (N).parameterFunctor (χ t) (K).preservesBracket
local notation "Ev" t => (N).parameterEvaluation (K).preservesBracket (χ t)
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterEvaluation
  OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluationFixedFibre

include e d hd he in
/-- A single compact constituent below the bound detects the change of
the actual upper action at every nonzero deformation parameter. -/
theorem plateauTrivialLine_detects_varying_upper_action
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (δ : CompactType C) (η : Fin rank → ℤ)
    (hδ : (originalNativeCompactWeightData rank).IsHighestWeight δ
      (originalNativeCompactWeight rank (fun i ↦ (η i : ℂ))))
    (hcap : η 0 ≤ (m + 1 : ℕ))
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) (t : J → ℂ) :
    let F := lemma47SplitInducingCoefficient (n := rank) (m := m) (R := R) (j := l) (b := b)
      e d hd he (m + 1) k hk H
    let Y₀ := ((Std t).obj F)
    let c := lemma47SymmetricSquare rank
    letI := δ.action
    letI := Y₀.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) = 1 →
      ∃ (i₀ : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) (γ : CompactType C) (τ : Fin rank → ℤ),
        (originalNativeCompactWeightData rank).IsHighestWeight γ
          (originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))) ∧
        τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧
        letI := γ.action
        letI := compactPieriTensorCoaction δ c
        ∃ (f : Hom ℂ (ℂ ⊗[ℝ] C) (Vec γ) ((Vec δ) ⊗[ℂ] B)) (u : Vec γ),
          ∀ v : ℂ, v ≠ 0 →
            let t' := plateauTrivialLineParameters S t v
            let Y₁ := ((Std t').obj F)
            letI := Y₁.coaction
            ∃ i₁ : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₁.V,
              (∀ x, (Ev t) F (i₀ x) = (Ev t') F (i₁ x)) ∧
              ((upperTensorActionEvaluation (n := rank) Y₁ i₁.toLinearMap ((Ev t') F) -
                upperTensorActionEvaluation (n := rank) Y₀ i₀.toLinearMap ((Ev t) F)) (f u) ≠ 0) := by
  intro F Y₀ c hdim
  letI := δ.action
  letI := Y₀.coaction
  have hpos : 0 < Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) := by rw [hdim]; decide
  letI : Nontrivial (Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V) := Module.nontrivial_of_finrank_pos hpos
  refine (exists_ne (0 : Hom ℂ (ℂ ⊗[ℝ] C) (Vec δ) Y₀.V)).elim fun i₀ hi₀ ↦ ?_
  let φ := ((Ev t) F).comp i₀.toLinearMap
  have hφ : φ ≠ 0 := by
    intro h
    have hv (x : Vec δ) : (Ev t) F (i₀ x) = 0 := LinearMap.congr_fun h x
    have hz := zero_at_identity (N) (K).preservesBracket (χ t) F
      (V := Vec δ) (dV := δ.action)
      (lemma47_original_parabolic_compact_tangent_span rank w) (j := i₀) hv
    exact hi₀ (Hom.ext fun x ↦ LinearMap.congr_fun hz x)
  have hmap (p : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ) (x : Vec δ) :
      φ (atPoint (p.comp (lemma47SplitCompactComplexRestriction (n := rank) w).toAlgHom) δ.action x) =
        atPoint p F.coaction (φ x) := by
    let _ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) (Vec δ) :=
      Corestrict (lemma47SplitCompactComplexRestriction (n := rank) w).toCoalgHom
    let _ := F.coaction
    let q := (N).parameterEvaluationFixedFibre (K).preservesBracket (χ t) F δ.action (by rfl) i₀
    have hq : q.toLinearMap = φ :=
      LinearMap.ext fun y ↦ (N).parameterEvaluationFixedFibre_apply (K).preservesBracket (χ t)
        F δ.action (by rfl) i₀ y
    have heq := (atPoint_natural p q.toLinearMap q.map_coact x).symm
    rw [hq] at heq
    exact (congrArg φ (pairCoordinate_corestrict_atPoint
      (lemma47SplitCompactComplexRestriction (n := rank) w) δ.action p x).symm).trans heq
  refine (plateauTrivialLine_compactDetection e d hd he k hk H δ η hδ hcap c
      (lemma47SymmetricSquare_matrixAction rank) S a ha φ hφ hmap).elim fun γ hγ ↦ ?_
  refine hγ.elim fun τ hτ ↦ ?_
  letI := γ.action
  letI := compactPieriTensorCoaction δ c
  refine hτ.2.2.2.elim fun f hf ↦ ?_
  refine hf.elim fun u hu ↦ ?_
  refine ⟨i₀, γ, τ, hτ.1, hτ.2.1, hτ.2.2.1, f, u, ?_⟩
  intro v hv t' Y₁
  letI := Y₁.coaction
  refine (lemma47Split_exists_compactEquiv_of_parameters w d F t t').elim fun j hje ↦ ?_
  have hj := hje.2
  let i₁ := j.comp i₀
  have hmatch (x : Vec δ) : (Ev t) F (i₀ x) = (Ev t') F (i₁ x) := (hj (i₀ x)).symm
  refine ⟨i₁, hmatch, ?_⟩
  have hact := LinearMap.congr_fun
    (upperTensorActionEvaluation_sub_of_tmul (r := r) Y₀ Y₁ i₀.toLinearMap i₁.toLinearMap
      ((Ev t) F) ((Ev t') F) (S.map (plateauTrivialLineAxis e)) (v * (Complex.I / 4))
      (fun X x ↦ plateauTrivialLine_upper_action_sub (n := rank) e d hd he S t v F
        (U := Vec δ) i₀ i₁ hmatch X x)) (f u)
  have hscalar : v * (Complex.I / 4) ≠ 0 :=
    mul_ne_zero hv (div_ne_zero Complex.I_ne_zero (by norm_num))
  exact fun hz ↦ (smul_ne_zero hscalar hu) (hact.symm.trans hz)

end ClassicalFPP.SectionFour
