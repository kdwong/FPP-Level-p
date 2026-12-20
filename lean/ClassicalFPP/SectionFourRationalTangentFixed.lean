import ClassicalFPP.SectionFourRationalProductTangent
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.PointRepresentation

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u v

/-- Every rational vector annihilated by all algebraic tangent vectors
is fixed by every complex point. -/
def RationalTangentFixed (A : Type u) [CommRing A] [HopfAlgebra ℂ A] : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V) (v : V),
    (∀ D : AlgebraicGroupLieAlgebra ℂ A,
      LinearMap.tensorComponent (tangentFunctional A D) (d.coact v) = 0) →
    ∀ p : A →ₐ[ℂ] ℂ, atPoint p d v = v

theorem rationalTangentFixed_equiv {A B : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (e : A ≃ₐc[ℂ] B) (hA : RationalTangentFixed.{u,v} A) :
    RationalTangentFixed.{u,v} B := by
  intro V _ _ d w hw p
  let dA := transportedRationalCoaction d e.symm.toBialgHom
  have ht (D : AlgebraicGroupLieAlgebra ℂ A) :
      LinearMap.tensorComponent (tangentFunctional A D) (dA.coact w) = 0 := by
    change LinearMap.tensorComponent (tangentFunctional A D)
      (TensorProduct.map LinearMap.id e.symm.toBialgHom.toCoalgHom.toLinearMap (d.coact w)) = 0
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply,
      ← coordinateTangentMap_functional e.symm.toBialgHom D]
    exact hw _
  have h := hA V dA w ht (p.comp e.toBialgHom.toAlgHom)
  change atPoint (p.comp e.toBialgHom.toAlgHom)
    (corestrictRationalComodule e.symm.toBialgHom.toCoalgHom d) w = w at h
  rw [pairCoordinate_corestrict_atPoint] at h
  have hp : (p.comp e.toBialgHom.toAlgHom).comp e.symm.toBialgHom.toAlgHom = p := by
    ext a
    exact congrArg p (e.apply_symm_apply a)
  rwa [hp] at h

theorem rationalTangentFixed_product
    (A₁ A₂ : Type u) [CommRing A₁] [HopfAlgebra ℝ A₁]
    [CommRing A₂] [HopfAlgebra ℝ A₂]
    (h₁ : RationalTangentFixed.{u,v} (ℂ ⊗[ℝ] A₁))
    (h₂ : RationalTangentFixed.{u,v} (ℂ ⊗[ℝ] A₂)) :
    RationalTangentFixed.{u,v} (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) := by
  set_option backward.isDefEq.respectTransparency.types false in
    intro V _ _ d w hw p
    letI : Group (WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)) :=
      AlgHom.convGroup (R := ℂ) (A := ℂ ⊗[ℝ] A₁) (C := ℂ)
    letI : Group (WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) :=
      AlgHom.convGroup (R := ℂ) (A := ℂ ⊗[ℝ] A₂) (C := ℂ)
    let f := productCoordinateFst A₁ A₂
    let g := productCoordinateSnd A₁ A₂
    have ht {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
        (j : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] B)
        (D : AlgebraicGroupLieAlgebra ℂ B) :
        LinearMap.tensorComponent (tangentFunctional B D)
          ((transportedRationalCoaction d j).coact w) = 0 := by
      change LinearMap.tensorComponent (tangentFunctional B D)
        (TensorProduct.map LinearMap.id j.toCoalgHom.toLinearMap (d.coact w)) = 0
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
      change LinearMap.tensorComponent
        ((tangentFunctional B D).comp j.toCoalgHom.toLinearMap) (d.coact w) = 0
      rw [← coordinateTangentMap_functional
        (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := B) j D]
      exact hw _
    let E := productPointEquiv A₁ A₂
    let p₁ := (E (toConv p)).1
    let p₂ := (E (toConv p)).2
    have hf := h₁ V (transportedRationalCoaction d f) w (ht f) p₁.ofConv
    have hg := h₂ V (transportedRationalCoaction d g) w (ht g) p₂.ofConv
    change atPoint p₁.ofConv (corestrictRationalComodule f.toCoalgHom d) w = w at hf
    change atPoint p₂.ofConv (corestrictRationalComodule g.toCoalgHom d) w = w at hg
    rw [pairCoordinate_corestrict_atPoint] at hf hg
    let q₁ := toConv (p₁.ofConv.comp f.toAlgHom)
    let q₂ := toConv (p₂.ofConv.comp g.toAlgHom)
    have hq₁ : E q₁ = (p₁, 1) := by
      apply Prod.ext
      · apply WithConv.ext
        change p₁.ofConv.comp (f.comp (productCoordinateInl A₁ A₂)).toAlgHom = p₁.ofConv
        rw [productCoordinateFst_inl]; rfl
      · apply WithConv.ext
        change p₁.ofConv.comp (f.comp (productCoordinateInr A₁ A₂)).toAlgHom = _
        rw [productCoordinateFst_inr]
        apply AlgHom.ext
        intro a
        change p₁.ofConv (algebraMap ℂ (ℂ ⊗[ℝ] A₁) (Coalgebra.counit a)) =
          (1 : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) a
        rw [AlgHom.commutes, AlgHom.convOne_apply]
    have hq₂ : E q₂ = (1, p₂) := by
      apply Prod.ext
      · apply WithConv.ext
        change p₂.ofConv.comp (g.comp (productCoordinateInl A₁ A₂)).toAlgHom = _
        rw [productCoordinateSnd_inl]
        apply AlgHom.ext
        intro a
        change p₂.ofConv (algebraMap ℂ (ℂ ⊗[ℝ] A₂) (Coalgebra.counit a)) =
          (1 : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)) a
        rw [AlgHom.commutes, AlgHom.convOne_apply]
      · apply WithConv.ext
        change p₂.ofConv.comp (g.comp (productCoordinateInr A₁ A₂)).toAlgHom = p₂.ofConv
        rw [productCoordinateSnd_inr]; rfl
    have hp : q₁ * q₂ = toConv p := by
      apply E.injective
      rw [map_mul, hq₁, hq₂]
      change (p₁ * 1, 1 * p₂) = (p₁, p₂)
      rw [mul_one, one_mul]
    have hf' : atPoint q₁.ofConv d w = w := hf
    have hg' : atPoint q₂.ofConv d w = w := hg
    calc
      atPoint p d w = atPoint (q₁ * q₂).ofConv d w :=
        congrArg (fun k : WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) ↦
          atPoint k.ofConv d w) hp.symm
      _ = atPoint q₁.ofConv d (atPoint q₂.ofConv d w) := atPoint_convMul d q₁ q₂ w
      _ = w := by rw [hg', hf']

end ClassicalFPP.SectionFour
