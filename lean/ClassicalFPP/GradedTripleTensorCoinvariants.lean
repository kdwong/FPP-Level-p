import ClassicalFPP.GradedTensorCoinvariants
import ClassicalFPP.CoinvariantQuotient
import ClassicalFPP.RationalPointSeparation

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B X Y Z : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ B X]
  [AddCommGroup Y] [Module ℂ Y] [TauCeti.Comodule ℂ B Y]
  [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ B Z]
  (hB : AlgebraicPointsSeparate B)

local instance : TauCeti.Comodule ℂ B (Y ⊗[ℂ] Z) := tensor ℂ B Y Z
local instance : TauCeti.Comodule ℂ B (X ⊗[ℂ] Z) := tensor ℂ B X Z
local instance : TauCeti.Comodule ℂ B (X ⊗[ℂ] (Y ⊗[ℂ] Z)) := tensor ℂ B X (Y ⊗[ℂ] Z)
local instance : TauCeti.Comodule ℂ B (Y ⊗[ℂ] (X ⊗[ℂ] Z)) := tensor ℂ B Y (X ⊗[ℂ] Z)

private def swapFirstTwoTensorEquiv : X ⊗[ℂ] (Y ⊗[ℂ] Z) ≃ₗ[ℂ] Y ⊗[ℂ] (X ⊗[ℂ] Z) :=
  (TensorProduct.assoc ℂ X Y Z).symm.trans
    ((TensorProduct.congr (TensorProduct.comm ℂ X Y) (LinearEquiv.refl ℂ Z)).trans
      (TensorProduct.assoc ℂ Y X Z))

private theorem swapFirstTwoTensorEquiv_tmul (x : X) (y : Y) (z : Z) :
    (swapFirstTwoTensorEquiv (X := X) (Y := Y) (Z := Z)) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
      y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] z) := by
  simp [swapFirstTwoTensorEquiv]

/-- Interchange the first two factors of a triple tensor product of
rational representations. -/
def swapFirstTwoTensorHom : Hom ℂ B (X ⊗[ℂ] (Y ⊗[ℂ] Z)) (Y ⊗[ℂ] (X ⊗[ℂ] Z)) := by
  let E := swapFirstTwoTensorEquiv (X := X) (Y := Y) (Z := Z)
  refine ⟨E.toLinearMap, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p m
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x yz =>
    induction yz using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | tmul y z =>
      change E (atPoint p (tensor ℂ B X (Y ⊗[ℂ] Z)) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
        atPoint p (tensor ℂ B Y (X ⊗[ℂ] Z)) (E (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)))
      simp only [atPoint_tensor, E, swapFirstTwoTensorEquiv_tmul]

@[simp] theorem swapFirstTwoTensorHom_tmul (x : X) (y : Y) (z : Z) :
    swapFirstTwoTensorHom hB (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
      y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] z) := swapFirstTwoTensorEquiv_tmul x y z

theorem swapFirstTwoTensorHom_bijective :
    Function.Bijective (swapFirstTwoTensorHom (X := X) (Y := Y) (Z := Z) hB) :=
  (swapFirstTwoTensorEquiv (X := X) (Y := Y) (Z := Z)).bijective

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.CompactHecke

open ClassicalFPP.RationalComodule

variable {B U V X W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ B X]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  (H : AlgebraicGroupLieAlgebra ℂ B) (hB : AlgebraicPointsSeparate B)

local instance : TauCeti.Comodule ℂ B (U ⊗[ℂ] W) := tensor ℂ B U W
local instance : TauCeti.Comodule ℂ B (V ⊗[ℂ] W) := tensor ℂ B V W
local instance : TauCeti.Comodule ℂ B (X ⊗[ℂ] W) := tensor ℂ B X W
local instance : TauCeti.Comodule ℂ B (X ⊗[ℂ] (U ⊗[ℂ] W)) := tensor ℂ B X (U ⊗[ℂ] W)
local instance : TauCeti.Comodule ℂ B (X ⊗[ℂ] (V ⊗[ℂ] W)) := tensor ℂ B X (V ⊗[ℂ] W)
local instance : TauCeti.Comodule ℂ B (U ⊗[ℂ] (X ⊗[ℂ] W)) := tensor ℂ B U (X ⊗[ℂ] W)
local instance : TauCeti.Comodule ℂ B (V ⊗[ℂ] (X ⊗[ℂ] W)) := tensor ℂ B V (X ⊗[ℂ] W)

local notation "A[" V "]" => comoduleAction V (toConv (tangentFunctional B H))

include hB in
/-- Interchanging the two leading tensor factors preserves bijectivity of
the induced map of rational coinvariants. -/
theorem coinvariantMap_tensorMiddle_bijective_of_tensorMap
    (f : Hom ℂ B U V)
    (hg : Function.Bijective (coinvariantMap (Hom.tensorMap f (Hom.id ℂ B (X ⊗[ℂ] W))))) :
    Function.Bijective (coinvariantMap (Hom.tensorMap (Hom.id ℂ B X)
      (Hom.tensorMap f (Hom.id ℂ B W)))) := by
  let F := Hom.tensorMap (Hom.id ℂ B X) (Hom.tensorMap f (Hom.id ℂ B W))
  let G := Hom.tensorMap f (Hom.id ℂ B (X ⊗[ℂ] W))
  let a := swapFirstTwoTensorHom (X := X) (Y := U) (Z := W) hB
  let b := swapFirstTwoTensorHom (X := X) (Y := V) (Z := W) hB
  have ha := swapFirstTwoTensorHom_bijective (X := X) (Y := U) (Z := W) hB
  have hb := swapFirstTwoTensorHom_bijective (X := X) (Y := V) (Z := W) hB
  let e := coinvariantEquivOfSurjective a ha.2 (by rw [LinearMap.ker_eq_bot.mpr ha.1]; exact bot_le)
  let d := coinvariantEquivOfSurjective b hb.2 (by rw [LinearMap.ker_eq_bot.mpr hb.1]; exact bot_le)
  have h : b.comp F = G.comp a := by
    apply Hom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x uv =>
      induction uv using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul u w =>
        change b (x ⊗ₜ[ℂ] (f u ⊗ₜ[ℂ] w)) = G (a (x ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] w)))
        simp only [a, b, swapFirstTwoTensorHom_tmul, G, Hom.tensorMap_tmul, Hom.id_apply]
  have he (z : RationalCoinvariants (C := B) (V := X ⊗[ℂ] (U ⊗[ℂ] W))) :
      d (coinvariantMap F z) = coinvariantMap G (e z) := by
    obtain ⟨v, rfl⟩ := (coinvariantRelations B (X ⊗[ℂ] (U ⊗[ℂ] W))).mkQ_surjective z
    rw [coinvariantMap_mkQ, coinvariantEquivOfSurjective_mkQ,
      coinvariantEquivOfSurjective_mkQ, coinvariantMap_mkQ]
    exact congrArg (coinvariantRelations B (V ⊗[ℂ] (X ⊗[ℂ] W))).mkQ (DFunLike.congr_fun h v)
  constructor
  · intro x y hxy
    apply e.injective
    apply hg.1
    rw [← he x, ← he y, hxy]
  · intro y
    obtain ⟨z, hz⟩ := hg.2 (d y)
    obtain ⟨x, hx⟩ := e.surjective z
    exact ⟨x, d.injective ((he x).trans ((congrArg (coinvariantMap G) hx).trans hz))⟩

include hB in
/-- The middle coefficient inclusion induces an isomorphism on
triple-tensor coinvariants under the complementary weight bounds for the
coefficient and the two fixed factors. -/
theorem coinvariantMap_tensorMiddle_bijective_of_weight_bound
    {ι : Type*} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
    (f : Hom ℂ B U V) (hf : Function.Injective f.toLinearMap) (c : ℝ)
    (hV : (⨆ a : ℂ, (A[V]).eigenspace a) = ⊤)
    (hW : (⨆ b : ℂ, (A[X ⊗[ℂ] W]).eigenspace b) = ⊤)
    (hbound : ∀ b : ℂ, b.re < -c → (A[X ⊗[ℂ] W]).eigenspace b = ⊥)
    (hF : ∀ a : ℂ, a.re ≤ c → (A[V]).eigenspace a ≤ LinearMap.range f.toLinearMap) :
    Function.Bijective (coinvariantMap (Hom.tensorMap (Hom.id ℂ B X)
      (Hom.tensorMap f (Hom.id ℂ B W)))) :=
  coinvariantMap_tensorMiddle_bijective_of_tensorMap hB f
    (coinvariantMap_tensorMap_bijective_of_weight_bound H D hD i₀ h₀ f hf c hV hW hbound hF)

end ClassicalFPP.CompactHecke

