import AlgebraicFPP.InductionStageCompact
import AlgebraicFPP.GradedCoefficientEmbedding
import AlgebraicFPP.HighestGradeLine

/-! Detection of compact types at the top exterior grade. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
namespace InductionStage.NegativeGrading

variable [FiniteDimensional ℂ g] {I : InductionStage P B}
  (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair)
  (s : ℂ) (hs : ∀ v, U.action a.grading v = s • v)
  (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ A V)

local notation "E" => ⋀[ℂ]^n I.compactDirections
local notation "X" => I.induced n U
local notation "M" => corestrictRationalComodule I.compact.coordinate.toCoalgHom c

include hs in
/-- At the boundary of the grading inequality, the compact
multiplicity embeds into the coefficient. A central grading makes
its image a family of eigenvectors for every compact tangent. -/
theorem highest_embedding (hz : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ⁅a.tangent,D⁆ = 0)
    {u : E} {v : V} {r t : ℂ}
    (hu : HighestGrade (LieCochain.exteriorAction (I.compactGrade a.tangent) n) r u)
    (hv : letI := M
      HighestGrade (RationalComodule.lieAction (B := B) V a.tangent) t v)
    (he : r+t = s) :
    letI := c
    letI := (X).coaction
    letI := M
    ∃ F : Hom ℂ A V (X).V →ₗ[ℂ] U.V, Function.Injective F ∧
      (u = 0 → ∀ q, F q = 0) ∧
      (∀ D : AlgebraicGroupLieAlgebra ℂ B, ∃ z : ℂ, ∀ q,
        U.action (I.parabolicPair.inclusion D) (F q) = z • F q) ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ),
        LieCochain.exteriorAction (I.compactGrade D) n u = x • u →
        RationalComodule.lieAction (B := B) V D v = y • v → ∀ q,
          U.action (I.parabolicPair.inclusion D) (F q) = (x+y) • F q := by
  letI := c
  letI := (X).coaction
  letI := I.exteriorCompact n
  letI := M
  letI := tensor ℂ B (E) V
  letI := (I.coinduction.obj U).coaction
  have hu' : HighestGrade (RationalComodule.lieAction (B := B) (E) a.tangent) r u := by
    rw [I.exteriorCompact_action]
    exact hu
  have ht := HighestGrade.compact_tensor hu' hv
  rw [he] at ht
  obtain ⟨f,hf⟩ := I.compact_embedding U n c
  obtain ⟨g,hg,h₀,hD⟩ := a.coefficient_embedding U s hs ht
  refine ⟨g.comp f,hg.comp hf,?_,?_,?_⟩
  · intro h q
    exact h₀ (by rw [h,TensorProduct.zero_tmul]) (f q)
  · intro D
    obtain ⟨z,h⟩ := HighestGrade.scalar_of_central (V := (E) ⊗[ℂ] V)
      (l := AlgebraicGroupLieAlgebra ℂ B) (H := a.tangent) (s := s) (v := u ⊗ₜ[ℂ] v)
      (RationalComodule.lieAction (B := B) ((E) ⊗[ℂ] V)) ht D (hz D)
    exact ⟨z,fun q ↦ hD D z h (f q)⟩
  intro D x y hx hy q
  apply hD D (x+y) _ (f q)
  change coactComponent (tangentFunctional B D) (u ⊗ₜ[ℂ] v) = _
  rw [differential_tensor D]
  change RationalComodule.lieAction (B := B) (E) D u ⊗ₜ[ℂ] v +
    u ⊗ₜ[ℂ] RationalComodule.lieAction (B := B) V D v = _
  rw [I.exteriorCompact_action,hx,hy]
  simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]

end InductionStage.NegativeGrading

end ClassicalFPP
