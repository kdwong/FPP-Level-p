import ClassicalFPP.OrdinaryCompactEvaluation

/-! Compact Frobenius reciprocity with a fixed inducing coefficient. -/

noncomputable section

open TauCeti.Comodule

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {U : Type u} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)

local notation "S" => ((N.parameterFunctor χ hP).obj Z)
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom

/-- When the parameter is trivial on the compact inducing group,
evaluation takes values in the fixed compact coefficient. -/
def parameterEvaluationFixedFibre (hχ : (χ.value : B) = 1) :
    letI := c
    letI := (S).coaction
    letI : TauCeti.Comodule ℂ B U := Corestrict r
    letI := Z.coaction
    Hom ℂ A U (S).V →ₗ[ℂ] Hom ℂ B U Z.V := by
  let _ := c
  let _ := (S).coaction
  let _ : TauCeti.Comodule ℂ B U := Corestrict r
  let hc := N.parameterFibre_coaction_eq χ Z hχ
  let F (d : TauCeti.Comodule ℂ B Z.V) :=
    letI := d
    Hom ℂ A U (S).V →ₗ[ℂ] Hom ℂ B U Z.V
  exact hc ▸ (show F (W).coaction from N.parameterEvaluationCompactHom hP χ Z c)

theorem parameterEvaluationFixedFibre_apply (hχ : (χ.value : B) = 1)
    (j : letI := c; letI := (S).coaction; Hom ℂ A U (S).V) (u : U) :
    letI := c
    letI := (S).coaction
    letI : TauCeti.Comodule ℂ B U := Corestrict r
    letI := Z.coaction
    N.parameterEvaluationFixedFibre hP χ Z c hχ j u = N.parameterEvaluation hP χ Z (j u) := by
  let _ := c
  let _ := (S).coaction
  let _ : TauCeti.Comodule ℂ B U := Corestrict r
  let F (d : TauCeti.Comodule ℂ B Z.V) :=
    letI := d
    Hom ℂ A U (S).V →ₗ[ℂ] Hom ℂ B U Z.V
  have h (d : TauCeti.Comodule ℂ B Z.V) (hd : (W).coaction = d) :
      letI := d
      (hd ▸ (show F (W).coaction from N.parameterEvaluationCompactHom hP χ Z c) : F d) j u =
        N.parameterEvaluation hP χ Z (j u) := by
    cases hd
    rfl
  exact h Z.coaction (N.parameterFibre_coaction_eq χ Z hχ)

theorem parameterEvaluationFixedFibre_bijective (hχ : (χ.value : B) = 1)
    (h : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c)) :
    Function.Bijective (N.parameterEvaluationFixedFibre hP χ Z c hχ) := by
  let _ := c
  let _ := (S).coaction
  let _ : TauCeti.Comodule ℂ B U := Corestrict r
  let F (d : TauCeti.Comodule ℂ B Z.V) :=
    letI := d
    Hom ℂ A U (S).V →ₗ[ℂ] Hom ℂ B U Z.V
  have hb (d : TauCeti.Comodule ℂ B Z.V) (hd : (W).coaction = d) :
      letI := d
      Function.Bijective
        (hd ▸ (show F (W).coaction from N.parameterEvaluationCompactHom hP χ Z c) : F d) := by
    cases hd
    exact h
  exact hb Z.coaction (N.parameterFibre_coaction_eq χ Z hχ)

omit c in
/-- If compact Frobenius reciprocity holds at both parameters, equality
of the compact coefficient gives a compact isomorphism preserving evaluation. -/
theorem exists_parameterCompactEquiv_of_fixed_fibre
    (χ' : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (h : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP χ Z d))
    (h' : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ A U),
      Function.Bijective (N.parameterEvaluationCompactHom hP χ' Z d)) :
    let S' := ((N.parameterFunctor χ' hP).obj Z)
    letI := (S).coaction
    letI := S'.coaction
    ∃ j : Hom ℂ A (S).V S'.V, Function.Bijective j ∧
      ∀ x, N.parameterEvaluation hP χ' Z (j x) = N.parameterEvaluation hP χ Z x := by
  let S' := ((N.parameterFunctor χ' hP).obj Z)
  let _ := (S).coaction
  let _ := S'.coaction
  let F₁ := N.parameterEvaluationFixedFibre hP χ Z (S).coaction hχ
  let F₂ := N.parameterEvaluationFixedFibre hP χ' Z (S).coaction hχ'
  let G₁ := N.parameterEvaluationFixedFibre hP χ Z S'.coaction hχ
  let G₂ := N.parameterEvaluationFixedFibre hP χ' Z S'.coaction hχ'
  have hF₁ : Function.Injective F₁ :=
    (N.parameterEvaluationFixedFibre_bijective hP χ Z (S).coaction hχ (h _ (S).coaction)).1
  have hF₂ : Function.Surjective F₂ :=
    (N.parameterEvaluationFixedFibre_bijective hP χ' Z (S).coaction hχ' (h' _ (S).coaction)).2
  have hG₁ : Function.Surjective G₁ :=
    (N.parameterEvaluationFixedFibre_bijective hP χ Z S'.coaction hχ (h _ S'.coaction)).2
  have hG₂ : Function.Injective G₂ :=
    (N.parameterEvaluationFixedFibre_bijective hP χ' Z S'.coaction hχ' (h' _ S'.coaction)).1
  obtain ⟨j, hj⟩ := hF₂ (F₁ (Hom.id ℂ A (S).V))
  obtain ⟨k, hk⟩ := hG₁ (G₂ (Hom.id ℂ A S'.V))
  have hj' (x : (S).V) : N.parameterEvaluation hP χ' Z (j x) = N.parameterEvaluation hP χ Z x := by
    let _ : TauCeti.Comodule ℂ B (S).V := Corestrict r
    let _ := Z.coaction
    simpa only [F₁, F₂, N.parameterEvaluationFixedFibre_apply, Hom.id_apply] using
      congrArg (fun f : Hom ℂ B (S).V Z.V ↦ f x) hj
  have hk' (x : S'.V) : N.parameterEvaluation hP χ Z (k x) = N.parameterEvaluation hP χ' Z x := by
    let _ : TauCeti.Comodule ℂ B S'.V := Corestrict r
    let _ := Z.coaction
    simpa only [G₁, G₂, N.parameterEvaluationFixedFibre_apply, Hom.id_apply] using
      congrArg (fun f : Hom ℂ B S'.V Z.V ↦ f x) hk
  have hkj : k.comp j = Hom.id ℂ A (S).V := by
    apply hF₁
    let _ : TauCeti.Comodule ℂ B (S).V := Corestrict r
    let _ := Z.coaction
    ext x
    simp only [F₁, N.parameterEvaluationFixedFibre_apply, Hom.comp_apply, Hom.id_apply]
    exact (hk' (j x)).trans (hj' x)
  have hjk : j.comp k = Hom.id ℂ A S'.V := by
    apply hG₂
    let _ : TauCeti.Comodule ℂ B S'.V := Corestrict r
    let _ := Z.coaction
    ext x
    simp only [G₂, N.parameterEvaluationFixedFibre_apply, Hom.comp_apply, Hom.id_apply]
    exact (hj' (k x)).trans (hk' x)
  have hl : Function.LeftInverse (fun y ↦ k y) (fun x ↦ j x) :=
    fun x ↦ congrArg (fun f : Hom ℂ A (S).V (S).V ↦ f x) hkj
  have hr : Function.RightInverse (fun y ↦ k y) (fun x ↦ j x) :=
    fun x ↦ congrArg (fun f : Hom ℂ A S'.V S'.V ↦ f x) hjk
  exact ⟨j, ⟨hl.injective, hr.surjective⟩, hj'⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
