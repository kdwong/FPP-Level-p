import AlgebraicFPP.UnitaryCompactCoefficients
import AlgebraicFPP.UnitaryGeneratorAdjoint
import AlgebraicFPP.PieriAdjointCoefficient

/-! The compact adjoints on a positive lowest type and its neighboring type. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

def CompactAdjoints (C : UnitaryMatrixCoordinates F) (τ : CompactType A)
    (G : PositiveForm (Vᶜ τ)) : Prop :=
  ∀ X Y : K, ∀ i j : I, C.compactMatrixMap X = single i j 1 →
    C.compactMatrixMap Y = single j i 1 → IsAdjoint G (typeLie τ X) (typeLie τ Y)

theorem compact_adjoints (C : UnitaryMatrixCoordinates F) {X : Representations.{0} P}
    (H : X.InvariantHermitianForm F.conjugation) (f : (Vᶜ τ) →ₗ[ℂ] X.V)
    (hf : ∀ D v, f (typeLie τ D v) = X.action (P.inclusion D) (f v))
    (hp : ∀ x, x ≠ 0 → 0 < (H.toForm (f x) (f x)).re) :
    ∃ G, C.CompactAdjoints τ G ∧ ∀ x y, G.form x y = H.toForm (f x) (f y) := by
  let G : PositiveForm (Vᶜ τ) :=
    ⟨(H.toForm.compl₂ f).comp f,⟨fun x y ↦ H.hermitian.eq (f x) (f y)⟩,hp⟩
  refine ⟨G,?_,fun _ _ ↦ rfl⟩
  intro a b i j ha hb x y
  have h₁ : P.inclusion a = C.generatorUnit i j := C.lie.injective
    (ha.trans (C.lie_generatorUnit i j).symm)
  have h₂ : P.inclusion b = C.generatorUnit j i := C.lie.injective
    (hb.trans (C.lie_generatorUnit j i).symm)
  change H.toForm (f (typeLie τ a x)) (f y) = H.toForm (f x) (f (typeLie τ b y))
  rw [hf,hf,h₁,h₂]
  exact C.generator_adjoint_compact H _ _ (C.compact_unit_row a _ _ ha) _ _

variable {G : PositiveForm (Fin τ.dim → ℂ)}

theorem CompactCoefficients.adjoint (h : C.CompactCoefficients τ σ b)
    (hg : C.CompactAdjoints τ G) (hb : JointlyInjective b) :
    C.CompactAdjoints σ (pulled b G hb) :=
  fun T U i j ht hu ↦ (h T i j ht).pulled_adjoint (h U j i hu) hb (hg T U i j ht hu)

theorem CompactCoefficients.reverse (h : C.CompactCoefficients τ σ b)
    (hg : C.CompactAdjoints τ G) (hb : JointlyInjective b) :
    C.CompactCoefficients σ τ (reverseAdjoint b G (pulled b G hb)) := by
  intro T i j ht
  obtain ⟨U,hu⟩ := C.compact_unit j i (C.compact_unit_row T i j ht).symm
  exact (h T i j ht).reverse_pulled (h U j i hu) hb (hg T U i j ht hu)

end UnitaryMatrixCoordinates

end ClassicalFPP
