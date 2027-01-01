import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianSphericalRow
import AlgebraicFPP.HermitianPointAction
import AlgebraicFPP.VoganFactorTransfer

/-! The normalization for a spherical complex factor in Lemma 9.1.
The compact adjoint type is the space of traceless matrices. The first
complex Lie summand sees half the exponent on a real diagonal entry. -/

noncomputable section
open scoped Classical TensorProduct Matrix
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 460000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionNine
open ABPTV RationalComodule SectionFour ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  (Γ : PairConjugation P) (J : HC.{0} R.pair) (τ : CompactType A)

variable {n : ℕ}
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ

/-- The two complex summands in coordinates in which the complexified
compact algebra is diagonal. The real structure interchanges the two
summands and takes the negative conjugate transpose. -/
def AdjointCoordinates (ξ₀ : Fin (n+1) → ℝ) : Prop :=
  ∃ (L : l ≃ₗ⁅ℂ⁆ (M × M)) (ι : M →ₗ⁅ℂ⁆ l) (r : R.K ≃* Mˣ)
      (e : (Fin τ.dim → ℂ) →ₗ[ℂ] M),
    (∀ X, L (ι X) = (X,0)) ∧
    (∀ X, L (Γ.lie X) = (-(L X).2ᴴ,-(L X).1ᴴ)) ∧
    (∀ X, X ∈ P.inclusion.range ↔ (L X).1 = (L X).2) ∧
    (∀ k, (r (R.conjugatedPoint Γ k)).val = ((r k)⁻¹).valᴴ) ∧
    (∀ k X, L (R.pair.adjoint k X) =
      ((r k).val * (L X).1 * ((r k)⁻¹).val, (r k).val * (L X).2 * ((r k)⁻¹).val)) ∧
    Function.Injective e ∧
    (∀ X, X ∈ LinearMap.range e ↔ X.trace = 0) ∧
    (∀ k v, e (R.action τ.action k v) = (r k).val * e v * ((r k)⁻¹).val) ∧
    HasInfinitesimalCharacter (J.obj.lieAction.comp ι)
      (matrixShiftedCartanCharacter (n+1) (lowerCartanProjection (n+1))
        (fun i ↦ (ξ₀ i : ℂ)))

/-- The spherical adjoint assertion in the proof of Dong–Wong,
Conjecture 2.7, §4. Here the gap is a gap of the first parameter. -/
def SphericalAdjointStatement : Prop :=
  ∀ {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    [FiniteDimensional ℂ l] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
    (Γ : PairConjugation P) (_K : CompactRealization A),
    Γ.coordinate = CoordinateConjugation.complexification A →
    ∀ (J : HC.{0} R.pair) (τ : CompactType A)
      (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ),
      Simple J → H.toForm.Nondegenerate →
      (∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re) →
      ∀ {n : ℕ} (ξ₀ : Fin (n+1) → ℝ), AdjointCoordinates R Γ J τ ξ₀ → Antitone ξ₀ →
        (∀ i, ξ₀ i.rev = -ξ₀ i) →
        ∀ i : Fin n, 1 < ξ₀ i.castSucc - ξ₀ i.succ →
          ∃ v ∈ τ.isotypic (inCoordinates R J).coaction, (H.toForm v v).re < 0

variable [FiniteDimensional ℂ l] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

theorem SphericalAdjointStatement.exponents (dw : SphericalAdjointStatement)
    (K : CompactRealization A) (hc : Γ.coordinate = CoordinateConjugation.complexification A)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hs : Simple J) (hn : H.toForm.Nondegenerate)
    (hp : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
    (F : Factor) (e : AdjointCoordinates R Γ J τ (fun i ↦ F.ν i / 2)) :
    ComplexAdjointSigns R J H τ F := by
  intro i hi
  exact dw R Γ K hc J τ H hs hn hp _ e
    (fun _ _ hij ↦ div_le_div_of_nonneg_right (F.order hij) (by norm_num))
    (fun j ↦ by rw [F.symmetry, neg_div]) i (by linarith)

#print axioms SphericalAdjointStatement.exponents
end ClassicalFPP.SectionNine
