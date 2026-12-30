import AlgebraicFPP.HCForms
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.OriginalProductHarishChandra
import ClassicalFPP.ProductRealPointAction
import ClassicalFPP.ProductHermitianForms

noncomputable section
open Langlands.HarishChandra

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem rationalHom_atPoint {C M N : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (c : TauCeti.Comodule ℂ C M) (d : TauCeti.Comodule ℂ C N)
    (F : letI := c; letI := d; Hom ℂ C M N) (p : C →ₐ[ℂ] ℂ) (m : M) :
    F (atPoint p c m) = atPoint p d (F m) := by
  let _ := c
  let _ := d
  exact (atPoint_natural p F.toLinearMap F.map_coact m).symm

variable {A₁ A₂ g h G H : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  (P : CartanPair A₁ g) [ρ₁ : P.pairCoordinates.Presentation] (Q : CartanPair A₂ h) [ρ₂ : Q.pairCoordinates.Presentation]
  [ρ : (productCartanPair P Q).pairCoordinates.Presentation]

set_option maxHeartbeats 650000 in
private theorem rationalTensorHom_real
    {U V W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (c : RationalRepresentation (A₁ ⊗[ℝ] A₂) W)
    (J : letI := productRationalTensor c₁ c₂; letI := c
         Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] V) W)
    (k : A₁ →ₐ[ℝ] ℝ) (l : A₂ →ₐ[ℝ] ℝ) (u : U) (v : V) :
    J (atPoint (complexPoint A₁ k) c₁ u ⊗ₜ[ℂ] atPoint (complexPoint A₂ l) c₂ v) =
      atPoint (complexPoint (A₁ ⊗[ℝ] A₂)
        (Algebra.TensorProduct.lift k l (fun _ _ => Commute.all ..))) c (J (u ⊗ₜ[ℂ] v)) := by
  letI := productRationalTensor c₁ c₂
  letI := c
  have he := rationalHom_atPoint (productRationalTensor c₁ c₂) c J
    (complexPoint (A₁ ⊗[ℝ] A₂) (Algebra.TensorProduct.lift k l (fun _ _ => Commute.all ..)))
    (u ⊗ₜ[ℂ] v)
  exact (congrArg J (productRationalTensor_atRealPoints c₁ c₂ k l u v).symm).trans he

private theorem tensor_pullback_properties
    {U V W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : b.IsSymm) (h0 : b ≠ 0)
    (F : (U ⊗[ℂ] V) →ₗ[ℂ] W) (hF : Function.Bijective F) :
    let B := (b.compl₂ F).comp F
    B.IsSymm ∧ B ≠ 0 := by
  refine ⟨⟨fun x y ↦ hb.eq (F x) (F y)⟩, ?_⟩
  intro hz
  apply h0
  ext x y
  obtain ⟨s, rfl⟩ := hF.2 x
  obtain ⟨t, rfl⟩ := hF.2 y
  exact congrArg (fun c : (U ⊗[ℂ] V) →ₗ⋆[ℂ] (U ⊗[ℂ] V) →ₗ[ℂ] ℂ ↦ c s t) hz

private theorem tensor_pullback_group
    {U V W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {K L : Type u} (k₀ : K) (l₀ : L)
    (r : K → Module.End ℂ U) (s : L → Module.End ℂ V) (t : K → L → Module.End ℂ W)
    (hr : ∀ u, r k₀ u = u) (hs : ∀ v, s l₀ v = v)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb : ∀ k l x y, b (t k l x) (t k l y) = b x y)
    (F : (U ⊗[ℂ] V) →ₗ[ℂ] W)
    (he : ∀ k l u v, F (r k u ⊗ₜ[ℂ] s l v) = t k l (F (u ⊗ₜ[ℂ] v))) :
    let B := (b.compl₂ F).comp F
    (∀ k u u' v v', B (r k u ⊗ₜ[ℂ] v) (r k u' ⊗ₜ[ℂ] v') = B (u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] v')) ∧
    (∀ l u u' v v', B (u ⊗ₜ[ℂ] s l v) (u' ⊗ₜ[ℂ] s l v') = B (u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] v')) := by
  have h (k : K) (l : L) (u u' : U) (v v' : V) :
      b (F (r k u ⊗ₜ[ℂ] s l v)) (F (r k u' ⊗ₜ[ℂ] s l v')) =
        b (F (u ⊗ₜ[ℂ] v)) (F (u' ⊗ₜ[ℂ] v')) := by rw [he,he,hb]
  constructor
  · intro k u u' v v'
    have a := h k l₀ u u' v v'
    rw [hs,hs] at a
    exact a
  · intro l u u' v v'
    have a := h k₀ l u u' v v'
    rw [hr,hr] at a
    exact a

set_option maxHeartbeats 650000 in
private theorem tensor_pullback_lie
    {U V W : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (r : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Module.End ℂ U) (s : (ℂ ⊗[ℝ] h) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (t : (ℂ ⊗[ℝ] (g × h)) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hb : ∀ (z : g × h) x y, b (t (1 ⊗ₜ[ℝ] z) x) y + b x (t (1 ⊗ₜ[ℝ] z) y) = 0)
    (F : (U ⊗[ℂ] V) →ₗ[ℂ] W)
    (hL : ∀ Z T u v, F (r Z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] s T v) =
          t ((productComplexificationLieEquiv g h).symm (Z,T)) (F (u ⊗ₜ[ℂ] v))) :
    let B := (b.compl₂ F).comp F
    (∀ (z : g) u u' v v', B (r (1 ⊗ₜ[ℝ] z) u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] v') +
       B (u ⊗ₜ[ℂ] v) (r (1 ⊗ₜ[ℝ] z) u' ⊗ₜ[ℂ] v') = 0) ∧
    (∀ (z : h) u u' v v', B (u ⊗ₜ[ℂ] s (1 ⊗ₜ[ℝ] z) v) (u' ⊗ₜ[ℂ] v') +
       B (u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] s (1 ⊗ₜ[ℝ] z) v') = 0) := by
  let E := productComplexificationLieEquiv g h
  have hL₁ (z : g) (u : U) (v : V) :
      F (r (1 ⊗ₜ[ℝ] z) u ⊗ₜ[ℂ] v) =
        t (1 ⊗ₜ[ℝ] (z, 0)) (F (u ⊗ₜ[ℂ] v)) := by
    have he : (productComplexificationLieEquiv g h).symm (1 ⊗ₜ[ℝ] z, 0) =
        1 ⊗ₜ[ℝ] (z, 0) := by
      apply E.injective
      change E (E.symm (1 ⊗ₜ[ℝ] z, 0)) = E (1 ⊗ₜ[ℝ] (z, 0))
      rw [E.apply_symm_apply]
      simp only [E, productComplexificationLieEquiv_tmul, TensorProduct.tmul_zero]
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero, he]
      using hL ((1 : ℂ) ⊗ₜ[ℝ] z) 0 u v
  have hL₂ (z : h) (u : U) (v : V) :
      F (u ⊗ₜ[ℂ] s (1 ⊗ₜ[ℝ] z) v) =
        t (1 ⊗ₜ[ℝ] (0, z)) (F (u ⊗ₜ[ℂ] v)) := by
    have he : (productComplexificationLieEquiv g h).symm (0, 1 ⊗ₜ[ℝ] z) =
        1 ⊗ₜ[ℝ] (0, z) := by
      apply E.injective
      change E (E.symm (0, 1 ⊗ₜ[ℝ] z)) = E (1 ⊗ₜ[ℝ] (0, z))
      rw [E.apply_symm_apply]
      simp only [E, productComplexificationLieEquiv_tmul, TensorProduct.tmul_zero]
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, he]
      using hL 0 ((1 : ℂ) ⊗ₜ[ℝ] z) u v
  constructor
  · intro z u u' v v'
    change b (F _) (F _) + b (F _) (F _) = 0
    rw [hL₁,hL₁]
    exact hb (z,0) _ _
  · intro z u u' v v'
    change b (F _) (F _) + b (F _) (F _) = 0
    rw [hL₂,hL₂]
    exact hb (0,z) _ _

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem factor_tensor_real_form
    (X : HC.{u} ρ.pair)
    (HX : ABPTV.InvariantHermitianForm (P := (productCartanPair P Q)) ρ X) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hc₁ : ∀ z, Continuous fun k => (ε₁ k).ofConv z)
    (κ₁ : G → A₁ →ₐ[ℝ] ℝ) (hκ₁ : ∀ k, (ε₁ k).ofConv = complexPoint A₁ (κ₁ k))
    (Y₁ : HC.{u} ρ₁.pair) (Y₂ : HC.{u} ρ₂.pair)
    (hI₁ : (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).IsIrreducible)
    (F : (Y₁.obj.V ⊗[ℂ] Y₂.obj.V) →ₗ[ℂ] X.obj.V) (hF : Function.Bijective F)
    (hL : ∀ Z T u v, F (Y₁.obj.lieAction Z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Y₂.obj.lieAction T v) =
          X.obj.lieAction ((productComplexificationLieEquiv g h).symm (Z,T)) (F (u ⊗ₜ[ℂ] v)))
    (hFK : ∀ (k : A₁ →ₐ[ℝ] ℝ) (l : A₂ →ₐ[ℝ] ℝ) (u : Y₁.obj.V) (v : Y₂.obj.V),
      F (ABPTV.actAtRealPoint (P := P) ρ₁ Y₁ k u ⊗ₜ[ℂ] ABPTV.actAtRealPoint (P := Q) ρ₂ Y₂ l v) =
        ABPTV.actAtRealPoint (P := (productCartanPair P Q)) ρ X (Algebra.TensorProduct.lift k l (fun _ _ => Commute.all ..))
          (F (u ⊗ₜ[ℂ] v))) :
    ∃ (H₁ : ABPTV.InvariantHermitianForm (P := P) ρ₁ Y₁) (H₂ : ABPTV.InvariantHermitianForm (P := Q) ρ₂ Y₂),
      H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
        ∀ u u' v v', HX.toForm (F (u ⊗ₜ[ℂ] v)) (F (u' ⊗ₜ[ℂ] v')) =
          H₁.toForm u u' * H₂.toForm v v' := by
  let B : (Y₁.obj.V ⊗[ℂ] Y₂.obj.V) →ₗ⋆[ℂ] (Y₁.obj.V ⊗[ℂ] Y₂.obj.V) →ₗ[ℂ] ℂ :=
    (HX.toForm.compl₂ F).comp F
  have hOne₁ (u : Y₁.obj.V) :
      ABPTV.actAtRealPoint (P := P) ρ₁ Y₁ (1 : WithConv (A₁ →ₐ[ℝ] ℝ)).ofConv u = u :=
    atPoint_complexPoint_one (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).coaction u
  have hOne₂ (v : Y₂.obj.V) :
      ABPTV.actAtRealPoint (P := Q) ρ₂ Y₂ (1 : WithConv (A₂ →ₐ[ℝ] ℝ)).ofConv v = v :=
    atPoint_complexPoint_one (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).coaction v
  have hb := tensor_pullback_properties HX.toForm HX.property.1 hHX F hF
  have hk := tensor_pullback_group (1 : WithConv (A₁ →ₐ[ℝ] ℝ)).ofConv
    (1 : WithConv (A₂ →ₐ[ℝ] ℝ)).ofConv
    (ABPTV.actAtRealPoint (P := P) ρ₁ Y₁) (ABPTV.actAtRealPoint (P := Q) ρ₂ Y₂)
    (fun k l ↦ ABPTV.actAtRealPoint (P := productCartanPair P Q) ρ X
      (Algebra.TensorProduct.lift k l (fun _ _ => Commute.all ..)))
    hOne₁ hOne₂ HX.toForm (fun k l ↦ HX.property.2.1 _) F hFK
  have hl := tensor_pullback_lie (g := g) (h := h) Y₁.obj.lieAction Y₂.obj.lieAction
    X.obj.lieAction HX.toForm HX.property.2.2 F hL
  exact ABPTV.factor_invariantHermitianForm (P := P) (Q := Q) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    Y₁ Y₂ ε₁ h₁ κ₁ hκ₁ hc₁ hI₁ B hb.1 hb.2 hk.1 hl.1 hk.2 hl.2

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An original irreducible Hermitian product module has irreducible
Harish--Chandra factors, nonzero invariant Hermitian factor forms, and
one rational tensor isomorphism realizing both factorizations. -/
theorem originalProduct_hermitian_tensor_decomposition
    (X : HC.{u} ρ.pair) (hX : (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).IsIrreducible)
    (HX : ABPTV.InvariantHermitianForm (P := (productCartanPair P Q)) ρ X) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ z, Continuous fun k => (ε₁ k).ofConv z)
    (hc₂ : ∀ z, Continuous fun l => (ε₂ l).ofConv z)
    (κ₁ : G → A₁ →ₐ[ℝ] ℝ) (hκ₁ : ∀ k, (ε₁ k).ofConv = complexPoint A₁ (κ₁ k)) :
    ∃ (Y₁ : HC.{u} ρ₁.pair) (Y₂ : HC.{u} ρ₂.pair)
        (H₁ : ABPTV.InvariantHermitianForm (P := P) ρ₁ Y₁) (H₂ : ABPTV.InvariantHermitianForm (P := Q) ρ₂ Y₂),
      (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).IsIrreducible ∧ (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).IsIrreducible ∧ H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
      letI := productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).coaction
      letI := (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.obj.V ⊗[ℂ] Y₂.obj.V) X.obj.V,
        Function.Bijective F ∧
        (∀ Z T u v, F (Y₁.obj.lieAction Z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Y₂.obj.lieAction T v) =
          X.obj.lieAction ((productComplexificationLieEquiv g h).symm (Z, T))
            (F (u ⊗ₜ[ℂ] v))) ∧
        ∀ u u' v v', HX.toForm (F (u ⊗ₜ[ℂ] v)) (F (u' ⊗ₜ[ℂ] v')) =
          H₁.toForm u u' * H₂.toForm v v' := by
  obtain ⟨Y₁, Y₂, hI₁, hI₂, F, hF, hL⟩ :=
    originalProduct_harishChandra_tensor_decomposition (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (ρ := ρ) P Q X hX ε₁ ε₂ h₁ h₂ hc₁ hc₂
  let c := productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).coaction
  let _ := c
  let _ := (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
  obtain ⟨H₁, H₂, hH₁, hH₂, hform⟩ :=
    factor_tensor_real_form (ρ₁ := ρ₁) (ρ₂ := ρ₂) (ρ := ρ) P Q X HX hHX ε₁ h₁ hc₁ κ₁ hκ₁
      Y₁ Y₂ hI₁ F.toLinearMap hF hL
      (rationalTensorHom_real
        (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ Y₁).coaction
        (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ Y₂).coaction
        (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction F)
  exact ⟨Y₁, Y₂, H₁, H₂, hI₁, hI₂, hH₁, hH₂, F, hF, hL, hform⟩

end ClassicalFPP

