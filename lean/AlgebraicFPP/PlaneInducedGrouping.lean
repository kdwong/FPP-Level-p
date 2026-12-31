import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedInduction
import AlgebraicFPP.PlaneEvaluationOnto

/-! Simplicity of the normalized coefficient after forming the blocks. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M) (X : Representations.{0} L)
    (hN : N.MeetsCompact) (hF : F.MeetsCompact)
    {W I l : Type} [AddCommGroup W] [Module ℂ W] [Group I] [LieRing l] [LieAlgebra ℂ l]
    {K H C J : Type} [Group K] [Group H] [Group C] [Group J]
    (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)
    (η : H →* WithConv (A →ₐ[ℂ] ℂ))
    (hη : SeparatingPointFamily fun a ↦ (η a).ofConv)
    (u : C →* WithConv (D →ₐ[ℂ] ℂ))
    (hu : SeparatingPointFamily fun a ↦ (u a).ofConv)
    (v : J →* WithConv (E →ₐ[ℂ] ℂ))
    (hv : SeparatingPointFamily fun a ↦ (v a).ofConv)
    (β : Representation ℂ I W) (ω : l →ₗ⁅ℂ⁆ End ℂ W)
    {φ : K →* ℤˣ} {ψ : H →* ℤˣ} {θ : I →* ℤˣ}
    (j : K →* H) (hj : ∀ k, (η (j k)).ofConv =
      (κ k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
    (a : C →* J) (ha : ∀ k, (v (a k)).ofConv =
      (u k).ofConv.comp F.parabolicData.compact.coordinate.toAlgHom)
    (p : J →* H) (q : J →* I) (d : H → J)
    (hd : ∀ h, ψ h = 1 → p (d h) = h ∧ q (d h) = 1)
    (i : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W) (hi : Function.Injective i)

local notation "S" => (N.parameterFunctor (zeroTwist N) hb).obj Z
local notation "Y" => (F.parameterFunctor (zeroTwist F) hc).obj X
local notation "ev" => N.parameterEvaluation hb (zeroTwist N) Z
local notation "ev₀" => F.parameterEvaluation hc (zeroTwist F) X
local notation "ρ" => (pointRepresentation Z.coaction).comp κ
local notation "σ" => (pointRepresentation (S).coaction).comp η
local notation "τ" => (pointRepresentation (Y).coaction).comp v

variable [FiniteDimensional ℂ g] [FiniteDimensional ℂ y]
    (P₀ : BlockProjection N F (l := l))
    (U₀ : TensorFrame Q v p q
      ((pointRepresentation ((N.parameterFunctor (zeroTwist N) hb).obj Z).coaction).comp η)
      ((N.parameterFunctor (zeroTwist N) hb).obj Z).action β ω)
    (hlin : ∀ z : F.parabolicData.parabolic,
      U₀.lie z.val = ((P₀.lin z).val,P₀.res z))
    (hp : ∀ k, ψ (j k) = φ k)
    (hsign : ∀ c, ψ (p c) = θ (q c))
    (hon : ∀ h b, ψ h = θ b → ∃ c, p c = h ∧ q c = b)
    (pull : ∀ z k, p z = j k → ∃ c, a c = z ∧
      ∀ x, i (atPoint (u c).ofConv X.coaction x) = TensorProduct.map (((pointRepresentation Z.coaction).comp κ) k) (β (q z)) (i x))
    (ht : ∀ z w, i (X.action z w) = (Z.action (P₀.factors z).1).rTensor W (i w) +
        (ω (P₀.factors z).2).lTensor Z.V (i w))
    {r : K} (R : Reflection φ r)
    {A₀ : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
    (w : A →ₐc[ℂ] A₀) (hw : Function.Surjective w)
    (hl : AlgebraicPointsSeparate A₀) (hr : IsLinearlyReductive.{0} A₀)
    (b : E →ₐc[ℂ] A₀) (res : ∀ h, ψ h = 1 → ∃ z : A₀ →ₐ[ℂ] ℂ,
      z.comp w.toAlgHom = (η h).ofConv ∧ z.comp b.toAlgHom = (v (d h)).ofConv)

variable {n : ℕ} {k : Fin n → ℕ} {pr : Fin n → m →ₗ⁅ℂ⁆ planeLie}
    {c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
    {χ : GroupLike ℂ B} (R₀ : DiscretePlaneTensorRealization Z k pr c χ)
    (det : GroupLike ℂ A) (det2 : det.val ^ 2 = 1)
    (detκ : ∀ a, detProduct c (κ a).ofConv = signValue (φ a))
    (detη : ∀ a, (η a).ofConv det.val = signValue (ψ a))
    (detm : N.parabolicData.compact.coordinate det.val = ∏ i, c i planeOrthogonalGenericMatrix.det)
    (hpos : ∀ i, 0 < k i)
    (hz : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
    (hs : Function.Surjective N.parabolicData.projection)
    (h0 : ((N.functor hb).obj Z).IsIrreducible)
    (hsF : Function.Surjective F.parabolicData.compact.coordinate)
    (hi' : Paired i ((pointRepresentation X.coaction).comp u) X.action φ ((pointRepresentation Z.coaction).comp κ) Z.action θ β ω)
    (simple : X.IsIrreducible)

include hN hF hk hη hu hv hj ha hd hi U₀ hlin hp hsign hon pull ht R hw hl hr res
  R₀ det2 detκ detη detm hpos hz hf hs h0 hsF hi' simple

theorem induced_grouping :
    ∃ G : Grouping X (Y), Full G.small.T G.small.d ∧ Full G.large.T G.large.d := by
  obtain ⟨U,hU,he⟩ := determinant N hb R₀ det det2 detm hpos
  have hT := discrete_signed R₀ hpos
  obtain ⟨f,hfi,evf,hff⟩ := paired_induction N F hb hc Z X hN hF κ hk η hη u v hv β ω
    j hj a ha p q d hd i hi P₀ U₀ hlin hp hsign hon pull ht R w hw hl hr b res
    (hT.atCompact κ detκ) (hU.atCompact η detη) he
  let _ := simple.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  obtain ⟨y,hy⟩ := evaluation_onto F hc (zeroTwist F) X rfl hF hsF x
  have Rs : Reflection ψ (j r) := ⟨by rw [← map_mul,R.square,map_one],(hp r).trans R.sign⟩
  exact Orientation.grouping N hb R₀ det det2 detm κ hk η hη detκ detη R Rs
    u hu v hv θ β ω hpos hz hf hN.1 hs h0 i hi f hfi hi' hff (ev₀) ⟨y,fun h ↦ hx (hy.symm.trans h)⟩ evf

#print axioms induced_grouping
end ParityTensor
end ClassicalFPP.SectionSeven
