import ClassicalFPP.PairTensor
import ClassicalFPP.ParabolicInflation

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

private theorem idIntertwines {B₀ U : Type u} [AddCommGroup B₀] [Module ℂ B₀]
    [AddCommGroup U] [Module ℂ U] {a b : U →ₗ[ℂ] U ⊗[ℂ] B₀} (h : a = b) :
    b.comp (LinearMap.id : Module.End ℂ U) =
      (TensorProduct.map (LinearMap.id : Module.End ℂ U) (LinearMap.id : Module.End ℂ B₀)).comp a := by
  rw [LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_comp, h]

/-- Tensoring an intertwining map whose underlying tensor map is
invertible gives an isomorphism with that prescribed linear map. -/
private def tensorIsoOfMap {B₀ k : Type u}
    [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing k] [LieAlgebra ℂ k]
    {U : GKCoordinates B₀ k} [U.Presentation]
    (J K D : Representations.{u} U) (h₀ : AlgebraicPointsSeparate B₀)
    (f : J ⟶ K) (E : J.V ⊗[ℂ] D.V ≃ₗ[ℂ] K.V ⊗[ℂ] D.V)
    (he : (linearMap f).rTensor D.V = E.toLinearMap) :
    Representations.tensorProduct J D h₀ ≅ Representations.tensorProduct K D h₀ := by
  refine isoOfLinearEquiv (X := Representations.tensorProduct J D h₀)
    (Y := Representations.tensorProduct K D h₀) E ?_
  rw [← he]
  exact morphism_intertwines ((tensorRight D h₀).map f)

set_option allowUnsafeReducibility true in
attribute [local reducible] inflate Langlands.HarishChandra.ofActions

set_option maxHeartbeats 380000 in
/-- Restriction through an intermediate Lie algebra has the same underlying
operators as direct restriction. This remains true after tensoring by a fixed
coefficient module for the smaller pair. -/
def tensorRestrictionTriangle {B₀ g h k : Type u}
    [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing k] [LieAlgebra ℂ k]
    {S : GKCoordinates B₀ g} [S.Presentation] {M : GKCoordinates B₀ h} [M.Presentation]
    {U : GKCoordinates B₀ k} [U.Presentation]
    (a : k →ₗ⁅ℂ⁆ g) (ia : a.comp U.inclusion = S.inclusion)
    (ha : (a.toLinearMap.rTensor B₀).comp U.adjoint.coact = S.adjoint.coact.comp a.toLinearMap)
    (b : k →ₗ⁅ℂ⁆ h) (ib : b.comp U.inclusion = M.inclusion)
    (hb : (b.toLinearMap.rTensor B₀).comp U.adjoint.coact = M.adjoint.coact.comp b.toLinearMap)
    (c : h →ₗ⁅ℂ⁆ g) (ic : c.comp M.inclusion = S.inclusion)
    (hc : (c.toLinearMap.rTensor B₀).comp M.adjoint.coact = S.adjoint.coact.comp c.toLinearMap)
    (abc : ∀ x, a x = c (b x)) (h₀ : AlgebraicPointsSeparate B₀)
    (X : Representations.{u} S) (D : Representations.{u} U) :
    Representations.tensorProduct (inflate a ia ha X) D h₀ ≅
      Representations.tensorProduct (inflate b ib hb (inflate c ic hc X)) D h₀ := by
  let J := inflate a ia ha X
  let K := inflate b ib hb (inflate c ic hc X)
  have e : J.coact = K.coact :=
    (inflate_coact a ia ha X).trans ((inflate_coact b ib hb (inflate c ic hc X)).trans
      (inflate_coact c ic hc X)).symm
  let f : J ⟶ K := ofMap (X := J) (Y := K) (LinearMap.id : Module.End ℂ X.V)
    ⟨fun x v ↦ congrArg (fun y ↦ X.action y v) (abc x), idIntertwines (U := X.V) e⟩
  let E := LinearEquiv.refl ℂ (X.V ⊗[ℂ] D.V)
  have he : (linearMap f).rTensor D.V = E.toLinearMap := by
    change (LinearMap.id : Module.End ℂ X.V).rTensor D.V =
      (LinearMap.id : Module.End ℂ (X.V ⊗[ℂ] D.V))
    rw [LinearMap.rTensor_id]
  exact tensorIsoOfMap J K D h₀ f E he

end ClassicalFPP.Representations
