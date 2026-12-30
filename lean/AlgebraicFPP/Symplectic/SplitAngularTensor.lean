import AlgebraicFPP.UnitaryBlockSubquotient

/-! A translated angular constituent on one factor determines a
subquotient on the whole Levi through a surjective tensor map. -/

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

variable {A₀ B₁ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ B₁} [Q₁.ambientPair.Presentation]
open SectionSeven
variable {A₁ l' : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l'] [LieAlgebra ℂ l']
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) l'} [P₁.Presentation]
  {U : Representations.{0} Q₁.leviPair} {X : Representations.{0} P₁}
  {Y : Representations.{0} S}

theorem tensor_angular_subquotient (a : g → ℂ) (j : g → h → ℂ ⊗[ℝ] g₀)
    (e : l' ≃ₗ⁅ℂ⁆ Q.levi)
    (m : X.V ⊗[ℂ] Y.V →ₗ[ℂ] U.V) (hm : Function.Surjective m)
    (ht : ∀ (x : Q.levi) (y : h) (w : Q₁.l), w.val = j x.val y →
      ∀ v t, m (X.action (e.symm x) v ⊗ₜ[ℂ] t + v ⊗ₜ[ℂ] Y.action y t) =
        U.action w (m (v ⊗ₜ[ℂ] t)))
    (hY : HasFiniteMultiplicities Y.coaction) (hs : Q.ShiftedPrincipalSubquotient e (fun z ↦ a (e z).val) X) :
    Q.BlockSubquotient S id a j U := by
  obtain ⟨Z,hZ,ha⟩ := hs
  refine ⟨Z,Y,hZ,hY,?_⟩
  intro I d' b' hact
  apply ha.tensor_right m hm
  intro i
  obtain ⟨x,hx,y,w,c,hw,hb,hd⟩ := hact i
  let z : Q.levi := ⟨x,hx⟩
  refine ⟨e.symm z,Y.action y,c,fun v t ↦ ?_,fun v t ↦ ?_⟩
  · rw [hb]
    change _ = (Z.action (e (e.symm z)) v + a (e (e.symm z)).val • v) ⊗ₜ[ℂ] t + _ + _
    rw [e.apply_symm_apply,TensorProduct.add_tmul,← TensorProduct.smul_tmul']
    dsimp only [z,id_eq]
    ac_rfl
  · rw [hd]
    exact congrArg (fun u ↦ u + c • m (v ⊗ₜ[ℂ] t)) (ht z y w hw v t).symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
