import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCoefficientBound

/-! The two row bounds in the ordering of the original blocks. -/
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
variable {μ ν : UnitaryWeight p q} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}
  {x : Fin τ.dim → ℂ} {G : PositiveForm (Fin τ.dim → ℂ)} {Q : PositiveForm (Fin σ.dim → ℂ)}
open UnitaryRows

theorem CompactCoefficients.support (h : C.CompactCoefficients τ σ b)
    (hd : d.IsValid) (hs : Supported b (raisedRow p q r))
    (hl : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      ∀ y, φ (typeLie τ T y) = (∑ i, μ.matrixEntry i * a i) * φ y)
    {y : Vᶜ σ} (hy : C.HighestLine σ ν y)
    (i j : I) (hi : raisedRow p q r i = true) (hj : raisedRow p q r j = false)
    (he : ∀ a : (I) → ℂ, (∑ k, ν.matrixEntry k * a k) =
      (∑ k, μ.matrixEntry k * a k) + (a i - a j))
    (u v : I) (hn : ∃ z, φ (b u v z) ≠ 0) :
    d.coordinateBlock j ≤ d.coordinateBlock v ∧ d.coordinateBlock u ≤ d.coordinateBlock i := by
  have he' : b u v ≠ 0 := by
    obtain ⟨z,hz⟩ := hn
    intro e
    exact hz (by rw [e,LinearMap.zero_apply,map_zero])
  obtain ⟨hu,hv⟩ := hs _ _ he'
  let f (s : Bool) (l : I) := if raisedRow p q r l = s then blockHeight d l else 0
  have hf (s : Bool) (k l : I) (e : row p q k = row p q l) (hkl : k < l) :
      f s l ≤ f s k := by
    have eg : raisedRow p q r l = raisedRow p q r k := by rw [raisedRow,raisedRow,e]
    simp only [f,eg]
    split
    · exact d.height_antitone hd _ _ e hkl
    exact le_rfl
  have hm (s : Bool) := h.weak_bound hl hy i j he u v hn (f s) (hf s)
  have hh := hm false
  have ht := hm true
  simp [f,hi,hj,hu,hv] at hh ht
  exact ⟨le_of_not_gt fun hvj ↦ hh.not_gt ((height_le (d := d) v j).mpr hvj),
    le_of_not_gt fun hiu ↦ ht.not_gt ((height_le (d := d) i u).mpr hiu)⟩

theorem diagonalWeight_support (hx : x ≠ 0)
    (hφ : G.form x = G.form x x • φ)
    {u v : I} (he : diagonalWeight b G Q x u v ≠ 0) :
    ∃ z, φ (b u v z) ≠ 0 := by
  refine ⟨G.adjoint Q (b u v) x,?_⟩
  rw [diagonalWeight_eq b G Q x hx hφ]
  exact_mod_cast he

theorem diagonalWeight_corner (hs : Supported b (raisedRow p q r))
    {u v : I} (he : diagonalWeight b G Q x u v ≠ 0) :
    raisedRow p q r u = true ∧ raisedRow p q r v = false := by
  apply hs
  intro e
  apply he
  apply diagonalWeight_zero
  exact (congrArg (fun h ↦ G.adjoint Q h x) e).trans
    (by rw [G.adjoint_zero,LinearMap.zero_apply])

end UnitaryMatrixCoordinates

end ClassicalFPP
