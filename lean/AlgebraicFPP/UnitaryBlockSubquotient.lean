import AlgebraicFPP.UnitaryShiftedSubquotient
import AlgebraicFPP.UnitaryFirstQuotient
import AlgebraicFPP.ActionSubquotientTensor

/-! Constituents on the two summands of a covering Levi. -/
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

/-- The fine Levi representation is a subquotient of the tensor
product of a translated principal series and a representation on the
complementary summands. The formulation permits restriction along
any specified family of Lie algebra elements and a common scalar shift. -/
def BlockSubquotient (σ : l → g) (a : l → ℂ) (j : l → h → ℂ ⊗[ℝ] g₀)
    (U : Representations.{0} Q₁.leviPair) : Prop :=
  ∃ (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S),
    Q.IsPrincipalSeries Z ∧ HasFiniteMultiplicities Y.coaction ∧
    ∀ {I : Type} (e : I → Module.End ℂ U.V) (b : I → Module.End ℂ (Z.V ⊗[ℂ] Y.V)),
      (∀ i, ∃ (x : l) (hx : σ x ∈ Q.levi) (y : h) (w : Q₁.l) (c : ℂ),
        w.val = j x y ∧
        (∀ v t, b i (v ⊗ₜ[ℂ] t) =
          Z.action ⟨σ x,hx⟩ v ⊗ₜ[ℂ] t + v ⊗ₜ[ℂ] Y.action y t +
            a x • (v ⊗ₜ[ℂ] t) + c • (v ⊗ₜ[ℂ] t)) ∧
        ∀ u, e i u = U.action w u + c • u) → IsActionSubquotient e b

/-- Tensor the identified angular constituent with the remaining
factors of the covering Levi. -/
theorem block_subquotient_of_first (T : LeviCover Γ γ δ U X Y)
    (σ : l → g) (a : l → ℂ) (j : l → h → ℂ ⊗[ℝ] g₀)
    (e : l' ≃ₗ⁅ℂ⁆ Q.levi) (b : l' → ℂ)
    (he : ∀ (x : l) (hx : σ x ∈ Q.levi), ∃ z : l',
      e z = ⟨σ x,hx⟩ ∧ b z = a x ∧ ∀ y, (T.map.lie (z,y)).val = j x y)
    (hY : Y.IsHarishChandra) (h : Q.ShiftedPrincipalSubquotient e b X) :
    Q.BlockSubquotient S σ a j U := by
  obtain ⟨Z,hZ,ha⟩ := h
  letI := productRationalTensor X.coaction Y.coaction
  letI := (T.map.pull U).coaction
  let m : X.V ⊗[ℂ] Y.V →ₗ[ℂ] U.V := T.tensor.toLinearMap
  refine ⟨Z,Y,hZ,Y.admissible hY,?_⟩
  intro I d' b' ht
  apply ha.tensor_right m T.bijective.2
  intro i
  obtain ⟨x,hx,y,w,c,hw,hb,hd⟩ := ht i
  obtain ⟨z,he₁,he₂,hj⟩ := he x hx
  have hw' : w = T.map.lie (z,y) := Subtype.ext (hw.trans (hj y).symm)
  refine ⟨z,Y.action y,c,fun v t ↦ ?_,fun v t ↦ ?_⟩
  · rw [hb,← he₁,← he₂]
    change _ = (Z.action (e z) v + b z • v) ⊗ₜ[ℂ] t + _ + _
    rw [TensorProduct.add_tmul,← TensorProduct.smul_tmul']
    ac_rfl
  · rw [hd,hw']
    exact congrArg (fun u ↦ u + c • m (v ⊗ₜ[ℂ] t)) (T.action z y v t).symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
