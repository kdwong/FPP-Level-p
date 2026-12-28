import ClassicalFPP.PairExteriorPower
import ClassicalFPP.PairTensorAdjunction
import ClassicalFPP.MixedLieCochainAction
import ClassicalFPP.LieCochainNaturality
import ClassicalFPP.RelativeLieCohomology
import ClassicalFPP.PairCohomology

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  (hA : AlgebraicPointsSeparate A) (W X : Representations.{u} P) [FiniteDimensional ℂ W.V]

local notation "Ext" => Representations.exteriorPowerModule hA W

local instance cochainPairExteriorFinite (n : ℕ) : FiniteDimensional ℂ (Ext n).V :=
  Module.Finite.of_basis ((Module.finBasis ℂ W.V).exteriorPower n)

/-- The joint module of alternating cochains, realized as the tensor product
of the coefficient module and the dual of the exterior power. -/
abbrev cochainPairTerm (n : ℕ) : Representations.{u} P :=
  (Representations.tensorRight (Representations.finiteDualModule hA (Ext n)) hA).obj X

local notation "Term" => cochainPairTerm hA W X

/-- Evaluation identifies the tensor realization with alternating cochains. -/
def cochainPairEval (n : ℕ) : (Term n).V ≃ₗ[ℂ] Cochain W.V X.V n :=
  (Representations.tensorDualEval hA (Ext n) X).trans exteriorPower.alternatingMapLinearEquiv.symm

local notation "E" => cochainPairEval hA W X

set_option backward.isDefEq.respectTransparency false in
theorem cochainPairEval_action (n : ℕ) (x : g) (z : (Term n).V) :
    E n ((Term n).action x z) = cochainAction (X.action x) (W.action x) n (E n z) := by
  apply exteriorPower.alternatingMapLinearEquiv.injective
  apply LinearMap.ext
  intro v
  have h (y : (Term n).V) : exteriorPower.alternatingMapLinearEquiv (E n y) =
      Representations.tensorDualEval hA (Ext n) X y := LinearEquiv.apply_symm_apply _ _
  simp only [cochainAction_exterior_apply, h]
  exact Representations.tensorDualEval_action hA (Ext n) X x z v

set_option backward.isDefEq.respectTransparency false in
theorem cochainPairEval_atPoint (p : WithConv (A →ₐ[ℂ] ℂ)) (n : ℕ) (z : (Term n).V) :
    E n (atPoint p.ofConv (Term n).coaction z) =
      (atPoint p.ofConv X.coaction).compAlternatingMap
        ((E n z).compLinearMap (atPoint (p⁻¹).ofConv W.coaction)) := by
  apply AlternatingMap.ext
  intro v
  have h (y : (Term n).V) (w : Fin n → W.V) :
      Representations.tensorDualEval hA (Ext n) X y (exteriorPower.ιMulti ℂ n w) = E n y w := by
    have he : exteriorPower.alternatingMapLinearEquiv (E n y) =
        Representations.tensorDualEval hA (Ext n) X y := LinearEquiv.apply_symm_apply _ _
    calc
      _ = exteriorPower.alternatingMapLinearEquiv (E n y) (exteriorPower.ιMulti ℂ n w) :=
        congrArg (fun F : (Ext n).V →ₗ[ℂ] X.V ↦ F (exteriorPower.ιMulti ℂ n w)) he.symm
      _ = E n y w := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  have e := Representations.tensorDualEval_atPoint hA (Ext n) X p z (exteriorPower.ιMulti ℂ n v)
  rw [Representations.exteriorPowerModule_coaction] at e
  change _ = atPoint p.ofConv X.coaction (Representations.tensorDualEval hA (Ext n) X z
    (atPoint (p⁻¹).ofConv (exteriorPowerComodule W.coaction n) (exteriorPower.ιMulti ℂ n v))) at e
  rw [exteriorPower_atPoint, exteriorPower.map_apply_ιMulti, h, h] at e
  exact e

variable (ρ : W.V →ₗ[ℂ] Module.End ℂ X.V) (b : W.V →ₗ[ℂ] W.V →ₗ[ℂ] W.V)

private def cochainPairDifferential (n : ℕ) : (Term n).V →ₗ[ℂ] (Term (n + 1)).V :=
  (E (n + 1)).symm.toLinearMap.comp ((differential ρ b n).comp (E n).toLinearMap)

local notation "δ" => cochainPairDifferential hA W X ρ b

private theorem cochainPairEval_d (n : ℕ) (z : (Term n).V) :
    E (n + 1) (δ n z) = differential ρ b n (E n z) :=
  LinearEquiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- The Chevalley–Eilenberg complex in the category of joint modules,
when bracket and action are equivariant for the normalizing pair. -/
def cochainPairComplex
    (hskew : ∀ y z, b z y = -b y z)
    (hrep : ∀ y z v, ρ y (ρ z v) = ρ (b y z) v + ρ z (ρ y v))
    (hjac : ∀ y z t, b y (b z t) = b (b y z) t + b z (b y t))
    (hLieρ : ∀ x y v, X.action x (ρ y v) = ρ (W.action x y) v + ρ y (X.action x v))
    (hLieb : ∀ x y z, W.action x (b y z) = b (W.action x y) z + b y (W.action x z))
    (hPointρ : ∀ (p : A →ₐ[ℂ] ℂ) y v,
      atPoint p X.coaction (ρ y v) = ρ (atPoint p W.coaction y) (atPoint p X.coaction v))
    (hPointb : ∀ (p : A →ₐ[ℂ] ℂ) y z,
      atPoint p W.coaction (b y z) = b (atPoint p W.coaction y) (atPoint p W.coaction z)) :
    Representations.Cochain.{u} P where
  term := Term
  d := δ
  intertwines n := by
    refine ⟨?_, ?_⟩
    · intro x z
      apply (E (n + 1)).injective
      change E (n + 1) (δ n ((Term n).action x z)) =
        E (n + 1) ((Term (n + 1)).action x (δ n z))
      rw [cochainPairEval_d, cochainPairEval_action, cochainPairEval_action, cochainPairEval_d]
      exact (action_differential ρ b _ _ (hLieρ x) (hLieb x) (E n z)).symm
    · symm
      apply colinear_of_algebraicPoints hA
      intro p z
      let t := toConv p
      change δ n (atPoint t.ofConv (Term n).coaction z) =
        atPoint t.ofConv (Term (n + 1)).coaction (δ n z)
      apply (E (n + 1)).injective
      rw [cochainPairEval_d, cochainPairEval_atPoint, cochainPairEval_atPoint, cochainPairEval_d]
      apply (differential_natural ρ b ρ b hskew hskew
        (atPoint (t⁻¹).ofConv W.coaction) (atPoint t.ofConv X.coaction) (hPointb _) ?_ (E n z)).symm
      intro y v
      rw [hPointρ, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  square_zero n := by
    apply LinearMap.ext
    intro z
    apply (E (n + 2)).injective
    change E (n + 2) (δ (n + 1) (δ n z)) = E (n + 2) 0
    rw [map_zero, cochainPairEval_d, cochainPairEval_d]
    exact differential_square_zero ρ b hskew hrep hjac n (E n z)

end ClassicalFPP.LieCochain
