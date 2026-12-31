import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMixedInduction

/-! The positive blocks, with the remaining orthogonal action kept separate. -/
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
namespace ParityTensor
open PlaneCartan
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]

    {n : ℕ} (F : NormalizedData Q L)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (X : Representations.{0} L)

/-- Presentation of a positive block by full linear factors, the determinant
relation on their compact subgroups and a residual representation.
The classification, commutant and complement hypotheses concern only
the full linear induction at zero. -/
inductive CoupledBlocks [FiniteDimensional ℂ y] (k : Fin n → ℕ) (blocks : Fin n → ℝ) : Prop where
  | tensor
      {A B g m : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
      [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
      {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [hP : P.Presentation]
      {M : GKCoordinates B m} [hM : M.Presentation]
      (N : NormalizedData P M) (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
      (Z : Representations.{0} M) (hN : N.MeetsCompact)
      {W I l : Type} [AddCommGroup W] [Module ℂ W] [Group I] [LieRing l] [LieAlgebra ℂ l]
      {K H C J : Type} [Group K] [Group H] [Group C] [Group J]
      (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
      (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)
      (η : H →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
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
      [FiniteDimensional ℂ g]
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
      (w : (ℂ ⊗[ℝ] A) →ₐc[ℂ] A₀) (hw : Function.Surjective w)
      (hl : AlgebraicPointsSeparate A₀) (hr : IsLinearlyReductive.{0} A₀)
      (b : E →ₐc[ℂ] A₀) (res : ∀ h, ψ h = 1 → ∃ z : A₀ →ₐ[ℂ] ℂ,
        z.comp w.toAlgHom = (η h).ofConv ∧ z.comp b.toAlgHom = (v (d h)).ofConv)

      {pr : Fin n → m →ₗ⁅ℂ⁆ planeLie}
      {c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
      {χ : GroupLike ℂ B} (R₀ : DiscretePlaneTensorRealization Z k pr c χ)
      (det : GroupLike ℂ (ℂ ⊗[ℝ] A)) (det2 : det.val ^ 2 = 1)
      (detκ : ∀ a, detProduct c (κ a).ofConv = signValue (φ a))
      (detη : ∀ a, (η a).ofConv det.val = signValue (ψ a))
      (detm : N.parabolicData.compact.coordinate det.val = ∏ i, c i planeOrthogonalGenericMatrix.det)
      (hz : Z.IsIrreducible) (hf : FiniteTypeMultiplicities Z.coaction)
      (hs : Function.Surjective N.parabolicData.projection)
      (classification : DiscreteParameter blocks (angular k) →
        QuotientAndLowest ((N.functor hb).obj Z))
      (finite : FiniteDimensional ℂ ((N.functor hb).obj Z ⟶ (N.functor hb).obj Z))
      (splitOff : ∀ {T : Representations.{0} P} (e : T ⟶ (N.functor hb).obj Z),
        Function.Injective (linearMap e) → ∃ p : (N.functor hb).obj Z ⟶ T, e ≫ p = 𝟙 T)
      (hi' : Paired i ((pointRepresentation X.coaction).comp u) X.action φ ((pointRepresentation Z.coaction).comp κ) Z.action θ β ω)
      : CoupledBlocks k blocks

variable [FiniteDimensional ℂ y] {F X} {k : Fin n → ℕ} {blocks : Fin n → ℝ}

theorem CoupledBlocks.irreducible (B₀ : CoupledBlocks F X k blocks)
    (hF : F.MeetsCompact) (hsF : Function.Surjective F.parabolicData.compact.coordinate)
    (hpos : ∀ i, 2 ≤ k i) (simple : X.IsIrreducible) :
    ((F.parameterFunctor (zeroTwist F) hc).obj X).IsIrreducible := by
  cases B₀ with
  | tensor N hb Z hN κ hk η hη u hu v hv β ω j hj a ha p q d hd i hi
        P₀ U₀ hlin hp hsign hon pull ht R w hw hl hr b res R₀ det det2 detκ detη detm
        hz hf hs classification finite splitOff hi' =>
    exact mixed_parity_induction N F hb hc Z X hN hF κ hk η hη u hu v hv β ω
        j hj a ha p q d hd i hi P₀ U₀ hlin hp hsign hon pull ht R w hw hl hr b res
        R₀ det det2 detκ detη detm hpos hz hf hs blocks classification finite splitOff hsF hi' simple

#print axioms CoupledBlocks.irreducible
end ParityTensor
end ClassicalFPP.SectionSeven
