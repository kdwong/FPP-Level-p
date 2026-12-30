import AlgebraicFPP.SignatureDefiningAction
import AlgebraicFPP.RestrictedDefiningColumns
import AlgebraicFPP.OrthogonalTailInclusion
import AlgebraicFPP.OrthogonalCutSummands

/-! Restriction of the defining action to the real subgroup on the orthogonal tail. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionSeven
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "J₁" => OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "B" => ℂ ⊗[ℝ] A₁
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (B)

theorem HasSignatureAction.on_tail (h : HasSignatureAction P)
    (hp : AlgebraicPointsSeparate (B)) (hk : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (π : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] (B))
    (hs : ∀ Y : 𝔨₁, Supported (Set.range (j₀))
      ((φ) (P.inclusion (coordinateTangentMap π Y))).val)
    (hi : ∀ Y : 𝔨₁, ((φ) (P.inclusion (coordinateTangentMap π Y))).val.submatrix (j₀) (j₀) =
      ((ψ) (P₁.inclusion Y)).val) : HasSignatureAction P₁ := by
  have hj : Function.Injective (j₀) := tailAxes_inj hr ht
  letI : FiniteDimensional ℂ (𝔨₁) :=
    FiniteDimensional.of_injective P₁.inclusion.toLinearMap P₁.injective_inclusion
  obtain ⟨V,aV,mV,d,e,hd⟩ := h
  let f := (Fintype.equivFin (J₁)).symm
  let M := fun Y : 𝔨₁ ↦ ((φ) (P.inclusion (coordinateTangentMap π Y))).val
  obtain ⟨W,aW,mW,dW,b,hb⟩ := rational_basis_columns hp hk π d e ((j₀) ∘ f)
    (hj.comp f.injective) M (fun Y ↦ hd _) (fun Y i k h ↦
      let ⟨u,hu⟩ := (hs Y i _ h).1
      ⟨f.symm u,by rw [Function.comp_apply, f.apply_symm_apply,hu]⟩)
  letI := dW
  refine ⟨W,aW,mW,dW,b.reindex f,?_⟩
  intro Y
  ext i k
  rw [← hi Y]
  have h := congrArg (fun Z : Matrix (Fin (Fintype.card (J₁))) (Fin (Fintype.card (J₁))) ℂ ↦
    Z (f.symm i) (f.symm k)) (hb Y)
  simpa only [LinearMap.toMatrix_apply,Basis.reindex_apply,Basis.repr_reindex_apply,
    Matrix.submatrix_apply,Function.comp_apply,Equiv.apply_symm_apply,M] using h

end ClassicalFPP.SectionSix
