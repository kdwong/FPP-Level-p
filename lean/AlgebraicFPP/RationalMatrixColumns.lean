import AlgebraicFPP.MatrixCompactCover
import ClassicalFPP.RationalTangent
import ClassicalFPP.RationalFiniteDual

/-! Rational differentials on invariant subspaces and their contragredients. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {n : ℕ}
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable (hB : AlgebraicPointsSeparate B)

include hB in
theorem rational_matrix_columns [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    (e : Fin n → V) (he : LinearIndependent ℂ e) (X : 𝔨 → Matrix (Fin n) (Fin n) ℂ)
    (hx : ∀ t j, lieAction (B := B) V t (e j) = ∑ i, X t i j • e i) :
    RationalMatrixDifferential X := by
  let S := Submodule.span ℂ (Set.range e)
  have hs (t : 𝔨) (v : V) (hv : v ∈ S) : lieAction (B := B) V t v ∈ S := by
    change v ∈ Submodule.span ℂ (Set.range e) at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      rw [hx]
      exact S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ h k => rw [map_add]; exact S.add_mem h k
    | smul a x _ h => rw [map_smul]; exact S.smul_mem _ h
  let N := lieStableSubcomoduleOfConnected hB hb S hs
  letI : TauCeti.Comodule ℂ B S := N.instComodule
  let b : Basis (Fin n) ℂ S := Basis.span he
  refine ⟨S,_,_,N.instComodule,b,?_⟩
  intro t
  have h (j : Fin n) : lieAction (B := B) S t (b j) = ∑ i, X t i j • b i := by
    apply S.subtype_injective
    have he' (i : Fin n) : S.subtype (b i) = e i := Basis.coe_span_apply he i
    have hd : lieAction (B := B) V t (S.subtype (b j)) =
        S.subtype (lieAction (B := B) S t (b j)) := differential_natural t N.subtype _
    rw [← hd,he',hx,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,he']
  ext i j
  rw [LinearMap.toMatrix_apply,h,map_sum]
  simp [Finsupp.sum_apply,Finsupp.single_apply]

include hB in
theorem RationalMatrixDifferential.contragredient
    {X : 𝔨 → Matrix (Fin n) (Fin n) ℂ} (hx : RationalMatrixDifferential X) :
    RationalMatrixDifferential (fun t ↦ -(X t).transpose) := by
  obtain ⟨V,iV,mV,r,b,hr⟩ := hx
  letI : FiniteDimensional ℂ V := Module.Finite.of_basis b
  letI := r
  letI := finiteDual r hB
  refine ⟨Dual ℂ V,_,_,finiteDual r hB,b.dualBasis,?_⟩
  intro t
  ext i j
  change _ = (-(X t).transpose) i j
  rw [Matrix.neg_apply,transpose_apply,← hr t,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
    Basis.dualBasis_repr]
  exact (finiteDual_differential r hB t (b.dualBasis j) (b i)).trans (by
    rw [Basis.dualBasis_apply]; rfl)

end ClassicalFPP.CompactFactor
