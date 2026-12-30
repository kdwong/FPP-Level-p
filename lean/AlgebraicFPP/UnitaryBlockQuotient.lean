import AlgebraicFPP.UnitaryFineQuotient
import AlgebraicFPP.CharacterOnFirst

/-! The inducing character in the original Lie algebra on pure tensors. -/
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

/-- The inducing module on the fine Levi is a quotient of the
ordinary first-factor principal series and a module on the complementary
summands. The character differential is added on the ordinary factor. -/
def BlockQuotient (σ : l → g) (a : l → ℂ) (j : l → h → ℂ ⊗[ℝ] g₀)
    (U : Representations.{0} Q₁.leviPair) : Prop :=
  ∃ (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S),
    Q.IsPrincipalSeries Z ∧ HasFiniteMultiplicities Y.coaction ∧
    ∃ f : Z.V ⊗[ℂ] Y.V →ₗ[ℂ] U.V, Function.Surjective f ∧
      ∀ (x : l) (hx : σ x ∈ Q.levi) (y : h) (w : Q₁.l), w.val = j x y →
      ∀ v t, f (Z.action ⟨σ x,hx⟩ v ⊗ₜ[ℂ] t + v ⊗ₜ[ℂ] Y.action y t) +
        a x • f (v ⊗ₜ[ℂ] t) = U.action w (f (v ⊗ₜ[ℂ] t))

variable {Q₂ : ProperThetaStableParabolic P₀ B₂} [Q₂.ambientPair.Presentation]
  {γ : PairConjugation M} (π : SectionSeven.PairCover F.conjugation γ)
  (b₀ : AlgebraicCover (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) Q₂.leviPair (productPairCoordinates M S))

theorem fine_quotient (η : PairCharacter M) (U : Representations.{0} Q₁.leviPair)
    (hU : Q.BlockQuotient S π.lie η.differential (fun x y ↦ (b₀.lie (x,y)).val) U)
    (hJ : AlgebraicPointsSeparate (J)) :
    ∃ (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S),
      Q.IsPrincipalSeries Z ∧ HasFiniteMultiplicities Y.coaction ∧
        Q.FineQuotient S π b₀ hJ (inversePairCharacter (η.onFirst S)) Z Y U := by
  obtain ⟨Z,Y,hZ,hY,f,hf,ha⟩ := hU
  refine ⟨Z,Y,hZ,hY,f,hf,?_⟩
  intro x y w hw z
  rw [PairCharacter.inverse_onFirst_apply,neg_smul,← sub_eq_add_neg,eq_sub_iff_add_eq]
  let u := π.lie.symm x.val
  have hx : π.lie u ∈ Q.levi := (π.lie.apply_symm_apply x.val).symm ▸ x.property
  have he : (⟨π.lie u,hx⟩ : Q.levi) = x := Subtype.ext (π.lie.apply_symm_apply _)
  let T : Module.End ℂ (Z.V ⊗[ℂ] Y.V) :=
    (productPairTensor Q.leviPair S hJ Z Y).action (x,y)
  have hF : f.comp T + η.differential u • f = (U.action w).comp f := by
    apply TensorProduct.ext'
    intro v t
    have h := ha u hx y w hw v t
    rw [he] at h
    exact h
  exact LinearMap.congr_fun hF z

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
