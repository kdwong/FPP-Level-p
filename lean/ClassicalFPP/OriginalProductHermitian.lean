import ClassicalFPP.OriginalProductHarishChandra
import ClassicalFPP.ProductRealPointAction
import ClassicalFPP.ProductHermitianForms

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

private theorem rationalHom_atPoint {C M N : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (c : TauCeti.Comodule ℂ C M) (d : TauCeti.Comodule ℂ C N)
    (F : letI := c; letI := d; Hom ℂ C M N) (p : C →ₐ[ℂ] ℂ) (m : M) :
    F (atPoint p c m) = atPoint p d (F m) := by
  let _ := c
  let _ := d
  exact (atPoint_natural p F.toLinearMap F.map_coact m).symm

variable {A₁ A₂ g h G H W : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [AddCommGroup W] [Module ℂ W]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An original irreducible Hermitian product module has irreducible
Harish--Chandra factors, nonzero invariant Hermitian factor forms, and
one rational tensor isomorphism realizing both factorizations. -/
theorem originalProduct_hermitian_tensor_decomposition
    (X : HarishChandraAction (productCartanPair P Q) W) (hX : X.IsIrreducible)
    (HX : X.InvariantHermitianForm) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ z, Continuous fun k => (ε₁ k).ofConv z)
    (hc₂ : ∀ z, Continuous fun l => (ε₂ l).ofConv z)
    (κ₁ : G → A₁ →ₐ[ℝ] ℝ) (hκ₁ : ∀ k, (ε₁ k).ofConv = complexPoint A₁ (κ₁ k)) :
    ∃ (U V : ModuleCat.{u} ℂ) (Y₁ : HarishChandraAction P U) (Y₂ : HarishChandraAction Q V)
        (H₁ : Y₁.InvariantHermitianForm) (H₂ : Y₂.InvariantHermitianForm),
      Y₁.IsIrreducible ∧ Y₂.IsIrreducible ∧ H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
      letI := productRationalTensor Y₁.compactAction Y₂.compactAction
      letI := X.compactAction
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] V) W,
        Function.Bijective F ∧
        (∀ Z T u v, F (Y₁.lieAction Z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Y₂.lieAction T v) =
          X.lieAction ((productComplexificationLieEquiv g h).symm (Z, T))
            (F (u ⊗ₜ[ℂ] v))) ∧
        ∀ u u' v v', HX.toForm (F (u ⊗ₜ[ℂ] v)) (F (u' ⊗ₜ[ℂ] v')) =
          H₁.toForm u u' * H₂.toForm v v' := by
  obtain ⟨U, V, Y₁, Y₂, hI₁, hI₂, F, hF, hL⟩ :=
    originalProduct_harishChandra_tensor_decomposition P Q X hX ε₁ ε₂ h₁ h₂ hc₁ hc₂
  let c := productRationalTensor Y₁.compactAction Y₂.compactAction
  let _ := c
  let _ := X.compactAction
  let B : (U ⊗[ℂ] V) →ₗ⋆[ℂ] (U ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
    (HX.toForm.compl₂ F.toLinearMap).comp F.toLinearMap
  have hs : B.IsSymm := ⟨fun s t => HX.property.1.eq (F s) (F t)⟩
  have hne : B ≠ 0 := by
    intro hz
    apply hHX
    ext x y
    obtain ⟨s, rfl⟩ := hF.2 x
    obtain ⟨t, rfl⟩ := hF.2 y
    exact congrArg (fun b : (U ⊗[ℂ] V) →ₗ⋆[ℂ] (U ⊗[ℂ] V) →ₗ[ℂ] ℂ => b s t) hz
  have hFK (k : A₁ →ₐ[ℝ] ℝ) (l : A₂ →ₐ[ℝ] ℝ) (u : U) (v : V) :
      F (Y₁.actAtRealPoint k u ⊗ₜ[ℂ] Y₂.actAtRealPoint l v) =
        X.actAtRealPoint (Algebra.TensorProduct.lift k l (fun _ _ => Commute.all ..))
          (F (u ⊗ₜ[ℂ] v)) := by
    let p := complexPoint (A₁ ⊗[ℝ] A₂)
      (Algebra.TensorProduct.lift k l (fun _ _ => Commute.all ..))
    have hn := rationalHom_atPoint (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (M := U ⊗[ℂ] V) (N := W)
    have hn := hn c X.compactAction
    have hn := hn F p (u ⊗ₜ[ℂ] v)
    exact (congrArg F (productRationalTensor_atRealPoints
      Y₁.compactAction Y₂.compactAction k l u v).symm).trans hn
  have hKB (k : A₁ →ₐ[ℝ] ℝ) (l : A₂ →ₐ[ℝ] ℝ) (u u' : U) (v v' : V) :
      B (Y₁.actAtRealPoint k u ⊗ₜ[ℂ] Y₂.actAtRealPoint l v)
        (Y₁.actAtRealPoint k u' ⊗ₜ[ℂ] Y₂.actAtRealPoint l v') =
        B (u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] v') := by
    change HX.toForm (F _) (F _) = HX.toForm (F _) (F _)
    rw [hFK, hFK]
    exact HX.property.2.1 _ _ _
  have hOne₁ (u : U) :
      Y₁.actAtRealPoint (1 : WithConv (A₁ →ₐ[ℝ] ℝ)).ofConv u = u :=
    atPoint_complexPoint_one Y₁.compactAction u
  have hOne₂ (v : V) :
      Y₂.actAtRealPoint (1 : WithConv (A₂ →ₐ[ℝ] ℝ)).ofConv v = v :=
    atPoint_complexPoint_one Y₂.compactAction v
  let E := productComplexificationLieEquiv g h
  have hL₁ (z : g) (u : U) (v : V) :
      F (Y₁.lieAction (1 ⊗ₜ[ℝ] z) u ⊗ₜ[ℂ] v) =
        X.lieAction (1 ⊗ₜ[ℝ] (z, 0)) (F (u ⊗ₜ[ℂ] v)) := by
    have he : (productComplexificationLieEquiv g h).symm (1 ⊗ₜ[ℝ] z, 0) =
        1 ⊗ₜ[ℝ] (z, 0) := by
      apply E.injective
      change E (E.symm (1 ⊗ₜ[ℝ] z, 0)) = E (1 ⊗ₜ[ℝ] (z, 0))
      rw [E.apply_symm_apply]
      simp only [E, productComplexificationLieEquiv_tmul, TensorProduct.tmul_zero]
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero, he]
      using hL (1 ⊗ₜ[ℝ] z) 0 u v
  have hL₂ (z : h) (u : U) (v : V) :
      F (u ⊗ₜ[ℂ] Y₂.lieAction (1 ⊗ₜ[ℝ] z) v) =
        X.lieAction (1 ⊗ₜ[ℝ] (0, z)) (F (u ⊗ₜ[ℂ] v)) := by
    have he : (productComplexificationLieEquiv g h).symm (0, 1 ⊗ₜ[ℝ] z) =
        1 ⊗ₜ[ℝ] (0, z) := by
      apply E.injective
      change E (E.symm (0, 1 ⊗ₜ[ℝ] z)) = E (1 ⊗ₜ[ℝ] (0, z))
      rw [E.apply_symm_apply]
      simp only [E, productComplexificationLieEquiv_tmul, TensorProduct.tmul_zero]
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, he]
      using hL 0 (1 ⊗ₜ[ℝ] z) u v
  obtain ⟨H₁, H₂, hH₁, hH₂, hform⟩ :=
    HarishChandraAction.factor_invariantHermitianForm Y₁ Y₂ ε₁ h₁ κ₁ hκ₁ hc₁ hI₁ B hs hne
      (by
        intro k u u' v v'
        simpa only [hOne₂] using (hKB k (1 : WithConv (A₂ →ₐ[ℝ] ℝ)).ofConv u u' v v'))
      (by
        intro z u u' v v'
        change HX.toForm (F _) (F _) + HX.toForm (F _) (F _) = 0
        rw [hL₁, hL₁]
        exact HX.property.2.2 (z, 0) _ _)
      (by
        intro l u u' v v'
        simpa only [hOne₁] using (hKB (1 : WithConv (A₁ →ₐ[ℝ] ℝ)).ofConv l u u' v v'))
      (by
        intro z u u' v v'
        change HX.toForm (F _) (F _) + HX.toForm (F _) (F _) = 0
        rw [hL₂, hL₂]
        exact HX.property.2.2 (0, z) _ _)
  exact ⟨U, V, Y₁, Y₂, H₁, H₂, hI₁, hI₂, hH₁, hH₂, F, hF, hL, hform⟩

end ClassicalFPP
