import AlgebraicFPP.CompactPointSurjection
import AlgebraicFPP.RealSubgroupClosure
import AlgebraicFPP.ProductCompact
import AlgebraicFPP.Symplectic.ClosedRealSubgroup
import AlgebraicFPP.Symplectic.RealQuotientPoint
import ClassicalFPP.RealPointHermitianAlgebraic

/-! Compact realizations of algebraic subgroups over the real numbers. -/
noncomputable section
open WithConv MeasureTheory TopologicalSpace
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV.CompactRealization
open SectionTen CompactHecke
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealization.complexPoints K

open CompactMultiplicity CompactFactor RationalComodule

theorem complexPoints_onto (u : Points (ℂ ⊗[ℝ] A))
    (hu : (CoordinateConjugation.complexification A).point u = u) :
    ∃ k, (ε) k = u := by
  obtain ⟨p,hp⟩ := realPoint_of_fixed u hu
  obtain ⟨k,hk⟩ := K.point_onto (toConv p)
  refine ⟨k,?_⟩
  change complexPointHom A (K.point k) = _
  rw [hk]
  exact WithConv.ext hp.symm

variable {B : Type} [CommRing B] [HopfAlgebra ℝ B]

include K in
/-- A closed subgroup defined over the reals inherits a compact realization. -/
theorem real_subgroup (r : A →ₐc[ℝ] B)
    (hs : Function.Surjective (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B)) : Nonempty (CompactRealization B) := by
  obtain ⟨H,hH,u,hc,hsep,hfix,_⟩ := closed_real_subgroup
    (CoordinateConjugation.complexification A) (CoordinateConjugation.complexification B)
    (ε) K.regular K.separating
    (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv)
    K.complexPoints_onto _ (conjugate_quotient r) hs hB
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  choose f hf using fun x ↦ realPoint_of_fixed (u x) (hfix x)
  have he (x : H) : complexPointHom B (toConv (f x)) = u x := WithConv.ext (hf x).symm
  let p : H →* WithConv (B →ₐ[ℝ] ℝ) :=
    { toFun := fun x ↦ toConv (f x)
      map_one' := complexPoints_injective B (by rw [he,map_one,map_one])
      map_mul' := fun x y ↦ complexPoints_injective B (by rw [he,map_mul,map_mul,he,he]) }
  refine ⟨{ K := H, point := p, separating := ?_, regular := ?_ }⟩
  · intro a b h
    apply hsep
    intro x
    change (u x).ofConv a = (u x).ofConv b
    rw [hf]
    exact h x
  intro b
  have h := hc b
  simp_rw [hf] at h
  exact h

include K in
theorem real_closure (S : Subgroup (G)) : Nonempty (CompactRealization (realCoordinate S)) :=
  K.real_subgroup (realRestriction S) (surjective S)
    (fun _ _ h ↦ CompactFactor.separating S _ _ fun _ ↦ h _)

end ClassicalFPP.ABPTV.CompactRealization
