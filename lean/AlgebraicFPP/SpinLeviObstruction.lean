import AlgebraicFPP.SpinTorusAxes
import ClassicalFPP.SectionSixProductCartan
import ClassicalFPP.ProductCoordinateTangentEquiv
import ClassicalFPP.SectionTenSubgroup
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.RationalStabilizerIdeal

/-! A common full rotation obstructs a direct product of compact Levi groups. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

/-- A circle with zero infinitesimal action fixes the vector. -/
private theorem torus_fixed {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : A →ₐc[ℂ] DiagonalLaurentCoordinate I) (c : TauCeti.Comodule ℂ A V) (v : V)
    (h : letI := c
         ∀ i, lieAction V (coordinateTangentMap f (diagonalLaurentTangent i)) v = 0) :
    TensorProduct.map LinearMap.id f.toLinearMap (c.coact v) =
      v ⊗ₜ[ℂ] (1 : DiagonalLaurentCoordinate I) := by
  let d := corestrictRationalComodule f.toCoalgHom c
  apply diagonalLaurent_coact_of_eigen d (0 : I → ℤ) v
  intro i
  simp only [Pi.zero_apply,Int.cast_zero,zero_smul]
  change LinearMap.tensorComponent (diagonalLaurentExponent i)
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (c.coact v)) = _
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
  have hi : LinearMap.tensorComponent
      (tangentFunctional A (coordinateTangentMap f (diagonalLaurentTangent i))) (c.coact v) = 0 := h i
  rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional] at hi
  exact hi

theorem halfTurn_of_zero_axis (f : A →ₐc[ℂ] DiagonalLaurentCoordinate I) (i : I)
    (h : coordinateTangentMap f (diagonalLaurentTangent i) = 0) (x : A) :
    halfTurn i (f x) = Coalgebra.counit (R := ℂ) x := by
  let j : Unit → I := fun _ ↦ i
  let g := (restrictTorus j).comp f
  let c : TauCeti.Comodule ℂ A A := inferInstance
  have ht := torus_fixed g c x (by
    intro k
    dsimp only [g]
    rw [coordinateTangentMap_comp, LieHom.comp_apply, restrictTorus_tangent]
    change (letI := c; lieAction A (coordinateTangentMap f (diagonalLaurentTangent i)) x) = 0
    rw [h, map_zero]
    rfl)
  have he : g x = Coalgebra.counit (R := ℂ) x • (1 : DiagonalLaurentCoordinate Unit) := by
    change TensorProduct.map LinearMap.id g.toLinearMap (Coalgebra.comul x) = _ at ht
    have hm (w : A ⊗[ℂ] A) :
        (TensorProduct.lid ℂ (DiagonalLaurentCoordinate Unit))
          ((Coalgebra.counit (R := ℂ)).rTensor _ (TensorProduct.map LinearMap.id g.toLinearMap w)) =
        g ((TensorProduct.lid ℂ A) ((Coalgebra.counit (R := ℂ)).rTensor _ w)) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul x y => simp; rfl
    have hh := hm (Coalgebra.comul x)
    rw [ht,Coalgebra.rTensor_counit_comul,LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul,TensorProduct.lid_tmul,one_smul] at hh
    exact hh.symm
  have hu := AlgHom.congr_fun (restrictTorus_halfTurn j ()) (f x)
  change halfTurn () (g x) = halfTurn i (f x) at hu
  rw [← hu, he, map_smul, map_one, smul_eq_mul, mul_one]

open LieModule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {e : Basis I ℂ D.h} (R : SpinTorus D e) (C : BottomLayerCartan D Q)

/-- The doubled rotation torus lies in the compact stabilizer of the grading. -/
theorem spin_torus_in_levi :
    ∃ u : B →ₐc[ℂ] DiagonalLaurentCoordinate I, u.comp Q.restriction = R.restrict ∧
      ∀ i, coordinateTangentMap u (diagonalLaurentTangent i) = (2 : ℂ) • C.tangent (e i) := by
  have hk : RingHom.ker Q.restriction.toAlgHom.toRingHom ≤
      RingHom.ker R.restrict.toAlgHom.toRingHom := by
    rw [Q.restriction_kernel]
    apply (rationalStabilizerIdeal_le_ker_iff P.adjoint.coact Q.grading.val R.restrict.toAlgHom).mpr
    apply torus_fixed R.restrict P.adjoint
    intro i
    have hh := P.adjoint_differential (P.compactTangentEquiv (e i)) Q.grading.val
    rw [P.compactTangentEquiv_inclusion,← C.include_eq] at hh
    rw [R.tangent,map_smul,LinearMap.smul_apply]
    have hz : ⁅(C.includeCompact (e i)).val, Q.grading.val⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero Q.C.h Q.C.h (C.includeCompact (e i)) Q.grading)
    rw [hz] at hh
    exact (congrArg ((2 : ℂ) • ·) hh).trans (smul_zero _)
  obtain ⟨u,hu⟩ := SectionTen.bialgebra_factor Q.restriction Q.restriction_surjective R.restrict hk
  refine ⟨u,hu,fun i ↦ ?_⟩
  apply SectionFour.coordinateTangentMap_injective_of_surjective Q.restriction Q.restriction_surjective
  rw [← LieHom.comp_apply, ← coordinateTangentMap_comp,hu,R.tangent,map_smul]
  have he : coordinateTangentMap Q.restriction (C.tangent (e i)) =
      Q.compactInclusion (C.tangent (e i)) := by
    apply tangentFunctional_injective
    rw [coordinateTangentMap_functional,Q.compact_differential]
  rw [he]
  congr 1
  apply P.injective_inclusion
  exact (P.compactTangentEquiv_inclusion _).trans
    ((C.tangent_eq _).symm.trans ((DFunLike.congr_fun Q.levi_inclusion _).trans
      (DFunLike.congr_fun Q.ambient_inclusion _)))

/-- The normalized axis of a rank-one ideal. Only its positive root line
and a single bracket generating the axis are needed. -/
def RankOneAxis {g : Type} [LieRing g] [LieAlgebra ℂ g] (H : g) : Prop :=
  ∃ x y : g, ⁅H,x⁆ = x ∧ ⁅x,y⁆ = H ∧ ∀ z, ⁅H,z⁆ = z → ∃ a : ℂ, z = a • x

theorem RankOneAxis.right_zero {g l r : Type} [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [LieRing r] [LieAlgebra ℂ r]
    {H : g} (h : RankOneAxis H) (p : g →ₗ⁅ℂ⁆ l) (q : g →ₗ⁅ℂ⁆ r)
    (hpq : Function.Bijective (p.prod q)) (hp : p H ≠ 0) : q H = 0 := by
  obtain ⟨x,y,hx,hy,hd⟩ := h
  have hn : p x ≠ 0 := by
    intro e
    apply hp
    rw [← hy,p.map_lie,e,zero_lie]
  obtain ⟨z,hz⟩ := hpq.2 (p x,0)
  have h₁ : p z = p x := congrArg Prod.fst hz
  have h₂ : q z = 0 := congrArg Prod.snd hz
  obtain ⟨a,rfl⟩ := hd z (by
    apply hpq.1
    apply Prod.ext
    · change p ⁅H,z⁆ = p z
      rw [p.map_lie,h₁,← p.map_lie,hx]
    · change q ⁅H,z⁆ = q z
      rw [q.map_lie,h₂,lie_zero])
  rw [map_smul] at h₁
  have ha : a = 1 := smul_left_injective ℂ hn (h₁.trans (one_smul ℂ _).symm)
  rw [ha,one_smul] at h₂
  rw [← hy,q.map_lie,h₂,zero_lie]

variable {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  (Φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))

private theorem tangent_product_bijective :
    Function.Bijective ((leftProjection Φ).prod (rightProjection Φ)) := by
  have h : Function.Bijective (coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := B) Φ.symm.toBialgHom) := by
    refine ⟨SectionFour.coordinateTangentMap_injective_of_surjective _ Φ.symm.surjective, ?_⟩
    intro t
    refine ⟨coordinateTangentMap (A := B) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) Φ.toBialgHom t, tangentFunctional_injective ?_⟩
    apply LinearMap.ext
    intro x
    rw [coordinateTangentMap_functional,LinearMap.comp_apply,coordinateTangentMap_functional,
      LinearMap.comp_apply]
    exact congrArg (tangentFunctional _ t) (Φ.apply_symm_apply x)
  unfold leftProjection rightProjection
  rw [coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (C := B) (productCoordinateInl A₁ A₂) Φ.symm.toBialgHom,
      coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (C := B) (productCoordinateInr A₁ A₂) Φ.symm.toBialgHom]
  exact (productCoordinateTangentEquiv A₁ A₂).bijective.comp h

include R C in
/-- If one coordinate vanishes in each factor, the common full rotation
is the identity in the ambient group. -/
theorem full_rotation_of_product (i j : I)
    (hi : leftProjection Φ (C.tangent (e i)) = 0)
    (hj : rightProjection Φ (C.tangent (e j)) = 0) :
    R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀) := by
  obtain ⟨u,hu,ht⟩ := spin_torus_in_levi R C
  let z := (halfTurn i).comp u.toAlgHom
  have he (k : I) (x : B) : z x = halfTurn k (u x) := by
    obtain ⟨a,rfl⟩ := Q.restriction_surjective x
    change halfTurn i (u (Q.restriction a)) = _
    rw [show u (Q.restriction a) = R.restrict a from DFunLike.congr_fun hu a]
    exact DFunLike.congr_fun ((R.full_rotation i).trans (R.full_rotation k).symm) a
  have hz {S : Type} [CommRing S] [HopfAlgebra ℂ S] (p : S →ₐc[ℂ] B) (k : I)
      (hk : coordinateTangentMap p (C.tangent (e k)) = 0) (x : S) :
      z (p x) = Coalgebra.counit (R := ℂ) (p x) := by
    rw [he k,CoalgHomClass.counit_comp_apply]
    apply halfTurn_of_zero_axis (u.comp p) k _ x
    rw [coordinateTangentMap_comp,LieHom.comp_apply,ht,map_smul,hk,smul_zero]
  have h (b : B) : z b = Coalgebra.counit (R := ℂ) b := by
    have sur : Function.Surjective Φ.symm.toBialgHom := Φ.symm.surjective
    obtain ⟨w,rfl⟩ := sur b
    obtain ⟨t,rfl⟩ := (productCoordinateTensorEquiv A₁ A₂).surjective w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [productCoordinateTensorEquiv_tmul, map_mul, map_mul, Bialgebra.counit_mul]
      exact congrArg₂ (· * ·)
        (hz (S := ℂ ⊗[ℝ] A₁) (Φ.symm.toBialgHom.comp (productCoordinateInl A₁ A₂)) i hi x)
        (hz (S := ℂ ⊗[ℝ] A₂) (Φ.symm.toBialgHom.comp (productCoordinateInr A₁ A₂)) j hj y)
  apply AlgHom.ext
  intro a
  rw [← R.full_rotation i,← hu]
  exact (h (Q.restriction a)).trans (CoalgHomClass.counit_comp_apply Q.restriction a)

/-- A retained rank-one axis forces the first factor to contain the
common full rotation. An omitted axis forces it into the second. -/
theorem productCartan_obstruction
    {g₁ : Type} [LieRing g₁] [LieAlgebra ℝ g₁]
    [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
    {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
    {r : D.h →ₗ[ℂ] D₁.h} {σ : CompactType A₂} {ξ : Dual ℂ D.h}
    (hz : R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀))
    (i j : I) (hi : r (e i) = 0) (hj : r (e j) ≠ 0)
    (ha : RankOneAxis (C.tangent (e j))) (S : ProductCartan C D₁ Φ r σ ξ) :
    False := by
  apply hz
  apply full_rotation_of_product R C Φ i j
  · rw [S.cartan,hi]
    exact map_zero _
  apply ha.right_zero (leftProjection Φ) (rightProjection Φ) (tangent_product_bijective Φ)
  rw [S.cartan]
  intro he
  apply hj
  apply Subtype.ext
  exact (compactTangentEquiv P₁).symm.injective (he.trans (map_zero _).symm)

#print axioms productCartan_obstruction

end ClassicalFPP.SectionSix
