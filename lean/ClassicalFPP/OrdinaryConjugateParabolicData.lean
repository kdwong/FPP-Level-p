import ClassicalFPP.OrdinaryConjugatePair
import ClassicalFPP.OrdinarySplitData

noncomputable section

set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option maxRecDepth 4096

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (D' : LieSubalgebra ℂ g)

local notation "R" => N.parabolicData
local notation "D" => N.parabolicData.parabolic

variable (p : (↥D') ≃ₗ⁅ℂ⁆ ↥N.parabolicData.parabolic)
variable (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
    (hp : ∀ x : D', θ x.val = (p x).val)
    (hk : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
      θ (N.parabolicData.ambientPair.inclusion t) = N.parabolicData.ambientPair.inclusion t)
    (ha : (θ.toLinearEquiv.toLinearMap.rTensor B).comp
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B) =
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B).comp θ.toLinearEquiv.toLinearMap)

section ChangeSplit

variable (e : g ≃ₗ⁅ℂ⁆ g) (a : l ≃ₗ⁅ℂ⁆ l)
    (he : ∀ x : D', e.symm x.val = (p x).val)
    (hei : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
      e (N.parabolicData.ambientPair.inclusion t) = N.parabolicData.ambientPair.inclusion t)
    (hea : (e.toLinearEquiv.toLinearMap.rTensor B).comp
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B) =
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B).comp e.toLinearEquiv.toLinearMap)
    (hai : ∀ t, a (L.inclusion t) = L.inclusion t)
    (haa : (a.toLinearEquiv.toLinearMap.rTensor B).comp L.adjoint.coact =
      L.adjoint.coact.comp a.toLinearEquiv.toLinearMap)

local notation "N'" => (N.conjugateParabolicWithLevi D' p e a he hei hea hai haa)

/-- Conjugating the split projection and the continuous parameter gives
the original continuous differential pulled back to the new parabolic. -/
def conjugateSplitData {H : Type u} [AddCommGroup H] [Module ℂ H]
    (S : SplitData N H) (t : H ≃ₗ[ℂ] H) : SplitData N' H where
  projection := t.toLinearMap.comp (S.projection.comp p.toLinearEquiv.toLinearMap)
  projection_surjective := t.surjective.comp (S.projection_surjective.comp p.surjective)
  character ν := N.conjugateParameter D' p (S.character (ν.comp t.toLinearMap))
  compact_trivial ν := S.compact_trivial (ν.comp t.toLinearMap)
  differential ν x := S.differential (ν.comp t.toLinearMap) (p x)

/-- Evaluation determines the compact-conjugacy isomorphism for the
transported split character, with the same inducing object whenever
the coefficient intertwines the Levi action under conjugation. -/
theorem exists_conjugateSplitIso {H : Type u} [AddCommGroup H] [Module ℂ H]
    (S : SplitData N H) (t : H ≃ₗ[ℂ] H) (ν : Module.Dual ℂ H)
    (Z : Representations.{u} L) (U : Z.V ≃ₗ[ℂ] Z.V)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : ∀ (X : Representations.{u} P) v,
      TensorProduct.map LinearMap.id (R).compact.coordinate.toCoalgHom.toLinearMap
        (X.coact (atPoint k.ofConv X.coaction v)) =
      TensorProduct.map (atPoint k.ofConv X.coaction) (R).compact.coordinate.toCoalgHom.toLinearMap
        (X.coact v))
    (hkx : ∀ x : D', atPoint k.ofConv P.adjoint x.val = (p x).val)
    (hU : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp Z.coact)
    (hLie : ∀ y v, U (Z.action y v) = Z.action (a y) (U v)) :
    let S' := N.conjugateSplitData D' p e a he hei hea hai haa S t
    let χ := S.character ν
    let χ' := S'.character (ν.comp t.symm.toLinearMap)
    let X := (N.parameterFunctor χ hP).obj Z
    ∃ E : X ≅ ((N').parameterFunctor χ' hP).obj Z,
      ((N').parameterEvaluation hP χ' Z).comp (Representations.linearMap E.hom) =
        U.toLinearMap.comp ((N.parameterEvaluation hP χ Z).comp (atPoint k.ofConv X.coaction)) := by
  intro S' χ χ' X
  have hd (x : D') : χ.differential (p x) = χ'.differential x := by
    have h₁ : χ.differential (p x) = ν (S.projection (p x)) := S.differential ν (p x)
    have h₂ := S'.differential (ν.comp t.symm.toLinearMap) x
    change χ'.differential x = ν (t.symm (t (S.projection (p x)))) at h₂
    rw [t.symm_apply_apply] at h₂
    exact h₁.trans h₂.symm
  have hD := N.halfDensity_eq_of_conjugate_kernel N' e.symm p he (by
    intro x
    change (R).projection (p x) = 0 ↔ a ((R).projection (p x)) = 0
    constructor
    · intro h
      exact h.symm ▸ a.map_zero
    · intro h
      exact a.injective (h.trans (a.map_zero).symm))
  apply N.exists_parameterIso_of_restricted_conjugacy N' hP χ Z χ' Z k rfl p hkx U _ _ hk
  · intro x z
    let z₀ : Z.V := z
    let z₁ : Z.V := U z₀
    let y := (R).projection (p x)
    let c : ℂ := N.halfDensity.differential (p x) + χ.differential (p x)
    let d : ℂ := (N').halfDensity.differential x + χ'.differential x
    have h₁ := congrArg (fun v : Z.V ↦ U v) (N.parameterFibre_action χ Z (p x) z₀)
    have h₂ : (pairCharacterTwist χ' ((N').inflationFunctor.obj Z)).action x z₁ =
        Z.action (a y) z₁ + d • z₁ := (N').parameterFibre_action χ' Z x z₁
    have h₃ : c = d := congrArg₂ (· + ·) (hD x) (hd x)
    exact h₁.trans ((by rw [map_add, map_smul, hLie, h₃] :
      U (Z.action y z₀ + c • z₀) = Z.action (a y) z₁ + d • z₁).trans h₂.symm)
  · have h₁ := N.parameterFibre_coaction_eq χ Z (S.compact_trivial _)
    have h₂ := (N').parameterFibre_coaction_eq χ' Z (S'.compact_trivial _)
    exact (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact.comp U.toLinearMap) h₂).trans
      (hU.trans (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦
        (U.toLinearMap.rTensor B).comp c.coact) h₁.symm))

end ChangeSplit

/-- With both the parabolic and its inducing data transported, the
algebraic induction comparison preserves the inducing coefficient. -/
theorem exists_parameterIso_conjugate
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter (R).parabolicPair) (Z : Representations.{u} L)
    (hA₀ : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk₀ : ∀ q, k * q = q * k) (hkθ : ∀ x, atPoint k.ofConv P.adjoint x = θ x)
    (hχ : (χ.value : B) = 1) :
    let N' := N.conjugateParabolic D' p θ hθ hp hk ha
    let χ' := N.conjugateParameter D' p χ
    let S := (N.parameterFunctor χ hP).obj Z
    let S' := ((N').parameterFunctor χ' hP).obj Z
    ∃ E : S ≅ S', ((N').parameterEvaluation hP χ' Z).comp (Representations.linearMap E.hom) =
      (N.parameterEvaluation hP χ Z).comp (atPoint k.ofConv S.coaction) := by
  intro N' χ' S S'
  have hχ' : (χ'.value : B) = 1 := hχ
  obtain ⟨E, hE⟩ := N.exists_parameterIso_of_central_conjugacy N' hP χ Z χ' Z
    hA₀ k hk₀ rfl p (fun x ↦ (hkθ x.val).trans (hp x)) (LinearEquiv.refl ℂ Z.V)
    (fun _ _ ↦ rfl) (by
      have h₁ := N.parameterFibre_coaction_eq χ Z hχ
      have h₂ := (N').parameterFibre_coaction_eq χ' Z hχ'
      let c₀ : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B :=
        (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coact
      let c₁ : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B :=
        (pairCharacterTwist χ' ((N').inflationFunctor.obj Z)).coact
      change c₁.comp LinearMap.id = (LinearMap.id : Z.V →ₗ[ℂ] Z.V).rTensor B ∘ₗ c₀
      calc
        _ = c₁ := LinearMap.comp_id c₁
        _ = c₀ := congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) (h₂.trans h₁.symm)
        _ = _ := by rw [LinearMap.rTensor_id, LinearMap.id_comp])
  exact ⟨E, hE.trans (LinearMap.id_comp _)⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData

