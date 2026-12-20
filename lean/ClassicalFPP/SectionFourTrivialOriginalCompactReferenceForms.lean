import ClassicalFPP.CompactAlgebraicCoefficientForm
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple
import ClassicalFPP.SectionFourOriginalCompactRealConjugation

noncomputable section

set_option quotPrecheck false

open WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance referenceRealKilling (n : ℕ) :
    LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance referenceComplexKilling (n : ℕ) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] C
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "s" => complexPointHom C
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀

/-- A rational compact representation separated by translates of a
linear evaluation admits a positive invariant form given by that
evaluation and a linear functional on the compact coefficients. -/
theorem exists_originalCompactReferenceForm
    {V E I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (c : TauCeti.Comodule ℂ A V) (ε : V →ₗ[ℂ] E) (b : Module.Basis I ℂ E)
    (hε : ∀ v, (∀ k : K, ε (atPoint (s k).ofConv c v) = 0) → v = 0) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ (k : K) x y, H (atPoint (s k).ofConv c x) (atPoint (s k).ofConv c y) = H x y) ∧
      ∃ Λ : (K → ℂ) →ₗ[ℂ] ℂ, ∀ x y,
        H x y = Λ (fun k ↦ finitelySupportedPairing (innerₛₗ ℂ)
          (b.repr (ε (atPoint (s k).ofConv c x)))
          (b.repr (ε (atPoint (s k).ofConv c y)))) := by
  classical
  obtain ⟨Λ, _, hi, hr, hp⟩ := exists_originalCompactPositiveCoordinateFunctional n
  exact exists_coordinate_compact_reference_form c ε b s
    (compactOriginalRealPoints_separating_family n) hε
    (CoordinateConjugation.complexification C) (compactOriginalRealPoint_conjugate n)
    Λ hr hp hi

/-- A positive invariant form on a compact type, obtained by applying
the compact coefficient pairing to the identity evaluation. -/
theorem exists_originalCompactInvariantPositiveForm {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ (k : K) x y, H (atPoint (s k).ofConv c x) (atPoint (s k).ofConv c y) = H x y) := by
  obtain ⟨H, hs, hp, hi, _⟩ := exists_originalCompactReferenceForm c LinearMap.id
    (Module.Free.chooseBasis ℂ V) (fun v hv ↦ by
      have h := hv 1
      change ((pointRepresentation c).comp s) 1 v = 0 at h
      simpa only [map_one, Module.End.one_apply] using h)
  exact ⟨H, hs, hp, hi⟩

end ClassicalFPP.SectionFour
