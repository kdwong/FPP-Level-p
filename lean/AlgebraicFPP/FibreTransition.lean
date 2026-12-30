import SharedGK.Modules.Basic
import AlgebraicFPP.CompactFibreAction
import AlgebraicFPP.Lemma37
import AlgebraicFPP.CompactRealization
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.PairCategory

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical

variable {A₀ g₀ W U : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


variable (K : CompactRealization A₀)
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

variable (X Y : ClassicalFPP.Representations.{0} P) {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Lemma 3.7 for morphisms of the pair. Only the normalization on the
specified copy of U is needed. The compact identification preserves
evaluation, while the morphism intertwines both differentiated actions. -/
theorem fibre_transition
    (e₁ : X.V →ₗ[ℂ] E) (e₂ : Y.V →ₗ[ℂ] E)
    (e : Representation.Equiv (krep X.coaction) (krep Y.coaction))
    (he : ∀ w, e₂ (e w) = e₁ w)
    (hs : ∀ w, (∀ k, e₂ (atPoint (K.complexPoints k).ofConv Y.coaction w) = 0) → w = 0)
    (α : RationalRepresentation A₀ W) (μ : RationalRepresentation A₀ U)
    (b : W →ₗ[ℂ] g) (j : U →ₗ[ℂ] X.V) (j' : U →ₗ[ℂ] Y.V)
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (hj : j.rTensor A ∘ₗ μ.coact = X.coact ∘ₗ j)
    (hj' : j'.rTensor A ∘ₗ μ.coact = Y.coact ∘ₗ j')
    (τ : CompactType A₀)
    (hm : Module.finrank ℂ (Representation.IntertwiningMap (krep τ.action) (krep X.coaction)) = 1)
    (f : X ⟶ Y) (hf : ∀ v, Representations.linearMap f (j v) = j' v)
    (u κ : ℂ) (φ : W ⊗[ℂ] U →ₗ[ℂ] E)
    (hφ : ∃ x : τ.isotypic (directionTensor α μ), φ x.val ≠ 0)
    (hplus : ∀ x ∈ τ.isotypic (directionTensor α μ),
      e₁ (compactFibreAction X b j x) = (u + κ) • φ x)
    (hminus : ∀ x ∈ τ.isotypic (directionTensor α μ),
      e₂ (compactFibreAction Y b j' x) = (u - κ) • φ x)
    (hreg : u + κ ≠ 0) :
    ∀ v ∈ τ.isotypic X.coaction,
      Representations.linearMap f v = ((u - κ) / (u + κ)) • e v := by
  let D : Representation.IntertwiningMap (krep (directionTensor α μ)) (krep X.coaction) :=
    ⟨compactFibreAction X b j,fun k ↦ LinearMap.ext fun x ↦
      (atPoint_natural (K.complexPoints k).ofConv _
        (compactFibreAction_equivariant X b j α μ hb hj) x).symm⟩
  let D' : Representation.IntertwiningMap (krep (directionTensor α μ)) (krep Y.coaction) :=
    ⟨compactFibreAction Y b j',fun k ↦ LinearMap.ext fun x ↦
      (atPoint_natural (K.complexPoints k).ofConv _
        (compactFibreAction_equivariant Y b j' α μ hb hj') x).symm⟩
  have hD (x) : Representations.linearMap f (D x) = D' x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul w v =>
      change Representations.linearMap f (compactFibreAction X b j (w ⊗ₜ[ℂ] v)) =
        compactFibreAction Y b j' (w ⊗ₜ[ℂ] v)
      rw [compactFibreAction_tmul, compactFibreAction_tmul, ← hf v]
      exact (Representations.morphism_intertwines f).1 (b w) (j v)
  rw [compactType_isotypic_eq_point_isotypic K.complexPoints K.separating] at hφ hplus hminus ⊢
  exact lemma37 (krep τ.action) _ _ _ D D' _ e e₁ e₂ he hs hm hD u κ φ
    hφ hplus hminus hreg

end ClassicalFPP.SectionThree
