import AlgebraicFPP.GradedEvaluationInjective
import AlgebraicFPP.HighestGradeTensor

/-! Compact multiplicity detected by a highest grade vector. -/
noncomputable section
open TauCeti.Comodule CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace InductionStage.NegativeGrading
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {I : InductionStage P B}
  (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair)
  (s : ℂ) (hs : ∀ v, U.action a.grading v = s • v)
local notation "Y" => I.coinduction.obj U
local notation "ε" => inducingEvaluation I.parabolic U I.ambientPresentation.preservesBracket

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]

include hs in
/-- Evaluation on the maximal grade gives an injection from the
compact multiplicity space into the inducing coefficient. The
eigenvalue of every other compact tangent is retained. -/
theorem coefficient_embedding_eval {v : V}
    (hv : HighestGrade (RationalComodule.lieAction (B := B) V a.tangent) s v) :
    letI := (Y).coaction
    ∃ F : Hom ℂ B V (Y).V →ₗ[ℂ] U.V, Function.Injective F ∧
      (∀ q, F q = (ε) (q v)) ∧
      (v = 0 → ∀ q, F q = 0) ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (t : ℂ),
        RationalComodule.lieAction (B := B) V D v = t • v → ∀ q,
        U.action (I.parabolicPair.inclusion D) (F q) = t • F q := by
  letI := (Y).coaction
  letI := U.coaction
  letI : AddCommGroup (Hom ℂ B V (Y).V) := Module.addCommMonoidToAddCommGroup ℂ
  let F : Hom ℂ B V (Y).V →ₗ[ℂ] U.V :=
    { toFun q := (ε) (q v)
      map_add' := fun x y ↦ map_add (ε) (x v) (y v)
      map_smul' := fun z q ↦ map_smul (ε) z (q v) }
  refine ⟨F,?_,fun _ ↦ rfl,?_,?_⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro q hq
    have h (x : V) (t : ℂ) (he : RationalComodule.lieAction (B := B) V a.tangent x = t • x) :
        (Y).action (I.ambientPair.inclusion a.tangent) (q x) = t • q x :=
      (LinearMap.congr_fun ((Y).differential a.tangent) (q x)).trans
        ((differential_natural a.tangent q x).trans ((congrArg q he).trans (map_smul q t x)))
    have hk : ∀ y, y ∈ LinearMap.ker q.toLinearMap := by
      apply hv.2
      · exact a.evaluation_detects U s hs (h v s hv.1) hq
      intro t ht y hy
      exact a.vanishing_below U s hs ht (h y t hy)
    apply Hom.toLinearMap_injective
    exact LinearMap.ext fun y ↦ LinearMap.mem_ker.mp (hk y)
  · rintro rfl q
    change (ε) (q 0) = _
    rw [map_zero,map_zero]
  intro D t ht q
  let e : Hom ℂ B (Y).V U.V :=
    ⟨ε,(inducingEvaluation_intertwines I.parabolic U I.ambientPresentation.preservesBracket).2.symm⟩
  exact (LinearMap.congr_fun (U.differential D) (F q)).trans
    ((differential_natural D (e.comp q) v).trans
      ((congrArg (e.comp q) ht).trans (map_smul (e.comp q) t v)))

include hs in
theorem coefficient_embedding {v : V}
    (hv : HighestGrade (RationalComodule.lieAction (B := B) V a.tangent) s v) :
    letI := (Y).coaction
    ∃ F : Hom ℂ B V (Y).V →ₗ[ℂ] U.V, Function.Injective F ∧
      (v = 0 → ∀ q, F q = 0) ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (t : ℂ),
        RationalComodule.lieAction (B := B) V D v = t • v → ∀ q,
        U.action (I.parabolicPair.inclusion D) (F q) = t • F q := by
  obtain ⟨F,hF,_,h₀,hD⟩ := a.coefficient_embedding_eval U s hs hv
  exact ⟨F,hF,h₀,hD⟩

end InductionStage.NegativeGrading

end ClassicalFPP
