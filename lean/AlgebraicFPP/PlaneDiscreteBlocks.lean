import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiscreteProduct

/-! The linear comparison at every multiple positive exponent on a deformation ray. -/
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
    {m : ℕ} {x : Fin r → ℝ} {k : Fin r → ℕ} {h : ℝ}
    (a : Grade r) [pM : (splitLevi P (M.F.H a.val)).Presentation]
    (X : Representations.{0} (splitLevi P (M.F.H a.val)))

include K in
theorem blocks_of_product (T₀ : SpinTorus D e) (hk : ∀ i, 2 ≤ k i)
    (hd : M.DiscreteProduct a.val X k) (hg : FullLinearSeries)
    (pl : Planes m k x h) :
    FullLinearBlocks (F := M.F) M.signs M.columns a X k x h := by
  intro t d _ _ hpos
  let L := {i : Fin r // 0 < x i}
  let n := Fintype.card L
  let e₁ : Fin n ≃ L := (Fintype.equivFin L).symm
  let f := e₁.toEmbedding.trans (Function.Embedding.subtype (fun i ↦ 0 < x i))
  have im (i) : i ∈ Set.range f ↔ 0 < x i := by
    constructor
    · rintro ⟨u,rfl⟩
      exact (e₁ u).property
    intro hi
    exact ⟨e₁.symm ⟨i,hi⟩,congrArg Subtype.val (e₁.apply_symm_apply _)⟩
  obtain ⟨hy,_,he⟩ := support_ray f im pl t a
  have hn : 0 < n := by
    obtain ⟨i,_,_,hi,_⟩ := hpos
    obtain ⟨u,_⟩ := (hy i).mpr hi
    exact Nat.zero_lt_of_lt u.isLt
  have hz : Function.Injective (face x a ∘ f) := by
    intro i j eij
    have e' : a.val (f i) = a.val (f j) := (he i).trans (eij.trans (he j).symm)
    exact f.injective (Sum.inl.inj (@a.property (.inl (f i)) (.inl (f j)) e'))
  refine ⟨n,f,im,on_sublist K M a.val X f _ _ d T₀ (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2)
    (hk i)) hd ?_⟩
  exact hg n hn (k ∘ f) (fun i ↦ hk (f i)) _ (fun i ↦ (hy _).mp ⟨i,rfl⟩) _ hz (subGrade f d)

#print axioms blocks_of_product
end MixedFrame
end ClassicalFPP.SectionSeven
