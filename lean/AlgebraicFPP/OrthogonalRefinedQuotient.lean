import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryBlockSubquotient
import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.UnitaryLeviCharacter
import AlgebraicFPP.OrthogonalRefinedLevi
import AlgebraicFPP.OrthogonalCompatibleSummand
import AlgebraicFPP.OrthogonalComplementTensor
import AlgebraicFPP.CoverFirstVector

/-! The refined orthogonal block as a principal-series subquotient.
The angular line and the labelled character pass to the first summand. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'}
local notation "L₁" => block φ s Q.grading.val
local notation "L₂" => block φ sᶜ Q.grading.val
local notation "L₃" => block φ s Q'.grading.val
local notation "L₄" => block φ sᶜ Q'.grading.val

open ABPTV SectionFour SectionSeven Langlands.HarishChandra CategoryTheory
namespace OrthogonalRefinement
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] [Q'.ambientPair.Presentation]
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  {p q : ℕ} {Γ : UnitarySignatureContext P' p q} {C : UnitaryMatrixCoordinates Γ}
  {B' D' : Type} [CommRing B'] [HopfAlgebra ℝ B'] [CommRing D'] [HopfAlgebra ℂ D']
  {d : UnitaryBlockDatum p q} (R : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B') D')
  (D : OrthogonalRefinement Q Q' φ s)
  (e : block φ s Q.grading.val ≃ₗ⁅ℂ⁆ g')
  (h : ∀ (x : block φ s Q.grading.val) (y : block φ sᶜ Q.grading.val),
    x.val + y.val ∈ Q'.l ↔ e x ∈ R.levi)
local notation "e₃" => OrthogonalRefinement.firstLevi D e R.levi h
local notation "J₀" => OrthogonalRefinement.product D R.levi (e₃)
local notation "j₀" => (J₀).toLieHom.comp (LieHom.inl ℂ R.levi (L₄))
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "U₃" => summandTangents Q' φ s
local notation "A₃" => coordinate (U₃)

theorem subquotient [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (K : CompactRealization A) (hk : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) {Z : Representations.{0} Q.leviPair}
    (T : OrthogonalSummand Q φ s hP Z) (hT : T.CompatibleComplement)
    (hd : d.IsValid) (u : ℝ)
    (U : Representations.{0} Q'.leviPair) (hi : U.IsIrreducible) (hc : U.IsHarishChandra)
    (ha : R.HasAngularLine u (U.action.comp (j₀)))
    (hχ : R.HasBlockCharacter u (U.action.comp (j₀))) :
    R.BlockSubquotient T.second e (fun x ↦ -(u : ℂ) * (C.lie (e x)).trace)
      (fun x y ↦ x.val + y.val) U := by
  obtain ⟨M,W,γ,Y,V,L,_,_,_,hY,hV,hh,hL⟩ :=
    D.cut.tensor_with_complement K hP hk (L₂) D.right T.second T.secondReal
      hT.1 hT.2.1 hT.2.2 U hi hc
  letI := W
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₃)) :=
    FiniteDimensional.of_injective M.inclusion.toLinearMap W.injective
  have he (x : L₃) : (j₀) ((e₃) x) = L.map.lie (x,0) := by
    apply Subtype.ext
    change ((J₀) ((e₃) x,0)).val = _
    rw [product_apply,LieEquiv.symm_apply_apply,hL]
    rfl
  have he' (x : R.levi) :
      (U.action.comp (L.map.lie.comp (LieHom.inl ℂ (L₃) (L₂)))) ((e₃).symm x) =
        (U.action.comp (j₀)) x :=
    congrArg U.action ((he ((e₃).symm x)).symm.trans
      (congrArg (j₀) (LieEquiv.apply_symm_apply (e₃) x)))
  obtain ⟨f,hf,hx⟩ := L.first_factor_injection hV.1
  have hq := R.shifted_principal_subquotient hd u (e₃) (inCoordinates W Y)
    (generated_connected (U₃)) ((inCoordinates_simple W Y).mp hY)
    (R.angular_line_of_projections (by
      intro v hv
      obtain ⟨k,hk',hkx⟩ := L.first_factor_separates v hv
      refine ⟨k,hk',fun x w ↦ ?_⟩
      have ht := hkx ((e₃).symm x) w
      rw [he'] at ht
      exact ht) ha)
    (R.block_character_of_injection f hf (by
      intro x w
      have ht := hx ((e₃).symm x) w
      rw [he'] at ht
      exact ht) hχ)
  refine R.block_subquotient_of_first T.second L _ _ _ _ _ ?_ hh hq
  intro x hx'
  have hx₃ := (in_refined_levi e R.levi h x).mpr hx'
  let z : L₃ := ⟨x.val,hx₃⟩
  refine ⟨z,Subtype.ext ?_,?_,fun y ↦ hL z y⟩
  · rw [firstLevi_apply]
    rfl
  rw [firstLevi_apply]
  rfl

end OrthogonalRefinement
end ClassicalFPP.CompactFactor
