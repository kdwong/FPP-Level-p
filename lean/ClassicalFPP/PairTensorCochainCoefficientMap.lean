import ClassicalFPP.RationalCochainCoefficientChange
import ClassicalFPP.PairSubquotients
import ClassicalFPP.PairCategory
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {B g N S : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup S] [Module ℂ S] [TauCeti.Comodule ℂ B S]
  (hB : AlgebraicPointsSeparate B) (cN : TauCeti.Comodule ℂ B N)

local notation "C" => fun (Y : Representations P) n ↦ LieCochain.Cochain N (S ⊗[ℂ] Y.V) n

/-- The rational conjugation coaction on cochains with tensor coefficients. -/
abbrev tensorCoefficientCochainCoaction (Y : Representations.{u} P) (n : ℕ) :
    TauCeti.Comodule ℂ B (C Y n) :=
  let _ := Y.coaction
  cochainComodule (V := S ⊗[ℂ] Y.V) cN (tensor ℂ B S Y.V) hB n

local notation "cC" => tensorCoefficientCochainCoaction hB cN (S := S)

variable {X Y Z : Representations.{u} P}

/-- A pair morphism induces a rational map on the cochains with tensor coefficients. -/
def tensorCoefficientCochainMap (f : X ⟶ Y) (n : ℕ) :
    let _ := cC X n
    let _ := cC Y n
    Hom ℂ B (C X n) (C Y n) := by
  let _ := X.coaction
  let _ := Y.coaction
  let F := Hom.tensorMap (Hom.id ℂ B S) (toComoduleHom (morphism_intertwines f))
  exact cochainPostcompose hB cN F n

local notation "G" => tensorCoefficientCochainMap hB cN (S := S)

theorem tensorCoefficientCochainMap_apply (f : X ⟶ Y) (n : ℕ) (p : C X n)
    (x : Fin n → N) : G f n p x = ((linearMap f).lTensor S) (p x) := rfl

variable (ι : N →ₗ⁅ℂ⁆ g)

local notation "ρ" => fun (Y : Representations P) ↦
  (LinearMap.lTensorHom S).comp (Y.action.comp ι).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap

theorem tensorCoefficientCochainMap_d (f : X ⟶ Y) (n : ℕ) (p : C X n) :
    G f (n + 1) (LieCochain.differential (ρ X) b n p) =
      LieCochain.differential (ρ Y) b n (G f n p) := by
  have h (x : N) (v : S ⊗[ℂ] X.V) :
      (linearMap f).lTensor S (ρ X x v) = ρ Y x ((linearMap f).lTensor S v) := by
    have hh : (linearMap f).comp (X.action (ι x)) =
        (Y.action (ι x)).comp (linearMap f) :=
      LinearMap.ext (morphism_intertwines f |>.1 (ι x))
    have hx := congrArg (fun F ↦ F.lTensor S) hh
    rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp] at hx
    exact LinearMap.congr_fun hx v
  exact LieCochain.differential_postcompose (ρ X) (ρ Y) b
    (fun x y ↦ (lie_skew y x).symm) ((linearMap f).lTensor S) h n p

theorem tensorCoefficientCochainMap_injective (f : X ⟶ Y)
    (hf : Function.Injective (linearMap f)) (n : ℕ) : Function.Injective (G f n) :=
  cochainPostcompose_injective ((linearMap f).lTensor S)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) (linearMap f) hf) n

theorem tensorCoefficientCochainMap_surjective (f : X ⟶ Y)
    (hf : Function.Surjective (linearMap f)) (n : ℕ) : Function.Surjective (G f n) :=
  cochainPostcompose_surjective ((linearMap f).lTensor S)
    (LinearMap.lTensor_surjective S hf) n

/-- The cochains with a tensor coefficient preserve short exact coefficient sequences. -/
theorem tensorCoefficientCochainMap_exact (f : X ⟶ Y) (q : Y ⟶ Z)
    (hf : Function.Injective (linearMap f)) (hq : Function.Surjective (linearMap q))
    (hex : Function.Exact (linearMap f) (linearMap q)) (n : ℕ) :
    Function.Exact (G f n) (G q n) :=
  cochainPostcompose_exact ((linearMap f).lTensor S) ((linearMap q).lTensor S)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) (linearMap f) hf)
    (lTensor_exact S hex hq) n

end ClassicalFPP.Representations
