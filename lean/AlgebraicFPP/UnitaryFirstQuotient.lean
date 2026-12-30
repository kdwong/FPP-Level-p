import AlgebraicFPP.UnitaryBlockQuotient
import AlgebraicFPP.CoverFirstCharacter

/-! Induction from a quotient on one summand of a covered Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D E h : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  [CommRing E] [HopfAlgebra ℝ E] [LieRing h] [LieAlgebra ℂ h]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  (S : GKCoordinates (ℂ ⊗[ℝ] E) h) [W : S.Presentation]

local notation "J" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
variable {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [M.Presentation]
  (hc : ∀ z : ℂ ⊗[ℝ] (B ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)
  (hk : ∀ z : ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)

local notation "K₁" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)
variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ B₁} [Q₁.ambientPair.Presentation]
open SectionSeven
variable {l' : Type} [LieRing l'] [LieAlgebra ℂ l']
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) l'} [P₁.Presentation]
  {Γ : PairConjugation Q₁.leviPair} {γ : PairConjugation P₁} {δ : PairConjugation S}
  {U : Representations.{0} Q₁.leviPair} {X : Representations.{0} P₁}
  {Y : Representations.{0} S}

/-- A principal series quotient on the first summand, expressed on
the covering Lie algebra with the prescribed scalar translation. -/
def ShiftedPrincipalQuotient (e : l' ≃ₗ⁅ℂ⁆ Q.levi) (a : l' → ℂ)
    (X : Representations.{0} P₁) : Prop :=
  ∃ (Z : Representations.{0} Q.leviPair), Q.IsPrincipalSeries Z ∧
    ∃ f : Z.V →ₗ[ℂ] X.V, Function.Surjective f ∧
      ∀ x v, f (Z.action (e x) v) + a x • f v = X.action x (f v)

/-- Tensor a surjection on the first summand with the identity on the
other summands, then use the product covering of the full Levi. -/
theorem block_quotient_of_first (T : LeviCover Γ γ δ U X Y)
    (σ : l → g) (a : l → ℂ) (j : l → h → ℂ ⊗[ℝ] g₀)
    (e : l' ≃ₗ⁅ℂ⁆ Q.levi) (b : l' → ℂ)
    (he : ∀ (x : l) (hx : σ x ∈ Q.levi), ∃ z : l',
      e z = ⟨σ x,hx⟩ ∧ b z = a x ∧ ∀ y, (T.map.lie (z,y)).val = j x y)
    (hY : Y.IsHarishChandra) (h : Q.ShiftedPrincipalQuotient e b X) :
    Q.BlockQuotient S σ a j U := by
  obtain ⟨Z,hZ,f,hf,ha⟩ := h
  let t := f.rTensor Y.V
  have ht : Function.Surjective t := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | add v w hv hw =>
      obtain ⟨x,rfl⟩ := hv
      obtain ⟨y,rfl⟩ := hw
      exact ⟨x+y,map_add t x y⟩
    | tmul v w =>
      obtain ⟨x,rfl⟩ := hf v
      exact ⟨x ⊗ₜ[ℂ] w,LinearMap.rTensor_tmul _ _ _ _⟩
  letI := productRationalTensor X.coaction Y.coaction
  letI := (T.map.pull U).coaction
  let m : X.V ⊗[ℂ] Y.V →ₗ[ℂ] U.V := T.tensor.toLinearMap
  refine ⟨Z,Y,hZ,Y.admissible hY,m.comp t,T.bijective.2.comp ht,?_⟩
  intro x hx y w hw v u
  obtain ⟨z,he₁,he₂,hj⟩ := he x hx
  have hw' : w = T.map.lie (z,y) := Subtype.ext (hw.trans (hj y).symm)
  rw [hw',← he₁,← he₂]
  have hc : m (X.action z (f v) ⊗ₜ[ℂ] u + f v ⊗ₜ[ℂ] Y.action y u) =
      U.action (T.map.lie (z,y)) (m (f v ⊗ₜ[ℂ] u)) := T.action z y (f v) u
  rw [← ha,TensorProduct.add_tmul,← TensorProduct.smul_tmul',add_right_comm,
    map_add m _ (b z • _),map_smul] at hc
  simpa only [LinearMap.comp_apply,t,map_add,LinearMap.rTensor_tmul] using hc

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
