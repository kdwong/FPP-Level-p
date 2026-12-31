import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpinProduct
import AlgebraicFPP.PlaneFullLinearSeries

/-! Restriction of the spin coefficient to the linear factors of positive exponent. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace MixedFrame
open OrdinaryGrading OrdinaryGrading.SplitMatrices OrdinaryGrading.PairedLines PlaneTensor
open SectionFour.RealPlane OrdinaryGrading.OrthogonalPlanes OrdinaryGrading.PlaneRotation

variable {r b : ℕ} {D : CompactWeightData P}
    {e : Basis (Fin r ⊕ Fin b) ℂ D.h}
    {o : PlaneSigns r b 0 1}
    {J : Type} [Fintype J] [DecidableEq J]
    {R₁ : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
    {fit : r ≤ b} (M : MixedFrame fit e o R₁ Θ)
    (x : Fin r → ℝ)
    [pc : (splitLevi P (M.F.H x)).Presentation]

local notation "U₁" => (M.signs.onList (Function.Embedding.refl (Fin r))).pair
local notation "p₀" => pointPullback (F := ℂ) (rationalStabilizerRestriction P.adjoint (M.F.H x))
local notation "inc" => (M.F.L.comp (SRV.elementCentralizer (M.F.H x)).incl).toLinearMap
local notation "mf" => (U₁).frame.gl.toLinearMap
local notation "Zi" => splitLevi P (M.F.H x)

inductive DiscreteProduct (X : Representations.{0} (Zi)) (k : Fin r → ℕ) : Prop where
  | mk {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
      {P₁ : GKCoordinates B l} [P₁.Presentation] (Z : Representations.{0} P₁)
      {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
      {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
      {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)
      (R : ProductCoordinates p c) (hR : StandardProduct R χ)
      {W G : Type} [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (δ : Representation ℂ G W) [IsIrreducible δ] (dim : finrank ℂ W = 2 ^ (b-r))
      (f : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W)
      (U : TensorInclusion X R (inc) (mf) (M.lifted x) δ f) : DiscreteProduct X k

variable (X : Representations.{0} (splitLevi P (M.F.H x))) {k : Fin r → ℕ}

omit ρ in
theorem product (d : M.DiscreteProduct x X k) : M.SpinProduct x X k := by
  obtain ⟨Z,T,R,hR,δ,dim,f,U⟩ := d
  exact .mk Z T R δ dim f U

variable {n : ℕ} (j : Fin n ↪ Fin r)
  (y z : Fin r → ℝ) (d : Grade r)

include K in
theorem on_sublist (T₀ : SpinTorus D e) (hk : ∀ i, 0 < k i)
    (hx : M.DiscreteProduct x X k)
    (hl : FullRealLinear (k ∘ j) (y ∘ j) (z ∘ j) (subGrade j d)) :
    LinearPlanes (F := M.F) (x := x) M.signs M.columns X j y z k d := by
  cases hx with
  | @mk _ _ _ _ _ _ _ _ Z _ _ _ T R hR W G _ _ _ _ δ _ dim f U =>
    cases hl with
    | @of_tensor H B m _ _ _ _ _ _ N₁ p₁ N₂ p₂ N i φ ψ Y A₀ grade ind R' hR' lie mat =>
      let A' : LinearColumns (y := y) j N i z φ ψ :=
        ⟨A₀.K,A₀.d,A₀.faithful,A₀.image,A₀.determinant,A₀.sign,A₀.small,A₀.large_action,
          A₀.small_action,A₀.skew⟩
      refine .of_tensor Y A' ?_ grade ind
      have hs := M.W.signed_lift M.signs M.columns M.tangent
        (Function.Embedding.refl (Fin r)) K (T₀.reorient (axisFlips o))
        M.realColumns fit Complex.I_mul_I M.turns
      refine { U := ExteriorSpace j ⊗[ℂ] W
               rmap := sublistMap T j ind.basis X f
               inj := sublistMap_injective T j ind.basis X R _ _ _ δ f U
               point := ?_
               action := ?_ }
      · intro w q hw eq v
        refine sublistMap_point T j ind.basis X R _ _ _ δ f U R' hR hR' hk w q ?_ v
        refine ⟨special_sublist j M.signs M.columns (OrthogonalPlanes.faithful M.columns M.tangent)
          (M.W.skew M.columns M.tangent) hs _ hw,?_⟩
        rw [mat,list_along]
        exact eq
      intro u t eq v
      refine sublistMap_lie T j ind.basis X R _ _ _ δ f U R' hR' u t ?_ v
      change M.F.L u.val = (U₁).frame.gl (expandBlock j (R'.lieMap t))
      rw [lie,list_frame]
      exact eq

#print axioms product
#print axioms on_sublist
end MixedFrame
end ClassicalFPP.SectionSeven
