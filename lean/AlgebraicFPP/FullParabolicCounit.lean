import ClassicalFPP.RationalCoinduction
import ClassicalFPP.InjectiveCorestriction

/-! Injectivity of ordinary coinduction evaluation for the full parabolic. -/
noncomputable section
open CategoryTheory ModuleCat Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]

namespace EnvelopingCoinduction

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

theorem counit_injective_of_top (p : LieSubalgebra ℂ g)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hp : p = ⊤) : Function.Injective (counit p d) := by
  have hs : Function.Surjective (inc p.incl) := by
    intro y
    induction y using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» x =>
      let x' : p := ⟨x,by rw [hp]; exact LieSubalgebra.mem_top x⟩
      refine ⟨ι x',?_⟩
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι] <;> rfl
    | algebraMap c => exact ⟨algebraMap ℂ (U p) c,AlgHom.commutes _ _⟩
    | add x y hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u + v,map_add _ _ _⟩
    | mul x y hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u * v,map_mul _ _ _⟩
  intro F G h
  let _ := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ d).toRingHom
  apply CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U g at u
  obtain ⟨v,rfl⟩ := hs u
  change F (1 : U g) = G (1 : U g) at h
  have e := eval_mul p d F v 1
  have e' := eval_mul p d G v 1
  rw [mul_one,h] at e
  rw [mul_one] at e'
  exact e.trans e'.symm

end EnvelopingCoinduction

namespace RationalCoinduction

theorem evaluation_injective_of_top (p : LieSubalgebra ℂ g)
    {P : GKCoordinates B g} [P.Presentation]
    {Q : GKCoordinates B p} [Q.Presentation]
    (Z : Representations.{0} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hp : p = ⊤) : Function.Injective (evaluation.{0,0,0} p Z hP) := by
  let d := EnvelopingCoinduction.action p Z.action
  let e := EnvelopingCoinduction.counit p Z.action
  let r : Module.End ℂ B := LinearMap.id
  have he := EnvelopingCoinduction.counit_injective_of_top p Z.action hp
  intro u v huv
  apply RationalAdjunction.cofreeInclusion_injective Z hP d e r
  apply TensorProduct.map_injective_of_flat_flat e r he Function.injective_id
  exact (RationalAdjunction.counit_cofreeTensor Z hP d e r u).symm.trans
    ((congrArg Z.coact huv).trans (RationalAdjunction.counit_cofreeTensor Z hP d e r v))

end RationalCoinduction

end ClassicalFPP
