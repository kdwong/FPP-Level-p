import AlgebraicFPP.Symplectic.PairAntiImage

/-! Conjugation of the actions on a stable nilradical. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}


open Representations
namespace PairAntiEquiv
variable (E : PairAntiEquiv P Q γ) (U : LieSubalgebra ℂ g)
variable (V : LieSubalgebra ℂ g)

private theorem end_bracket {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₛₗ[starRingEnd ℂ] N) (f g : Module.End ℂ M) :
    Antilinear.hom e e ⁅f,g⁆ = ⁅Antilinear.hom e e f, Antilinear.hom e e g⁆ := by
  change Antilinear.hom e e (f.comp g - g.comp f) =
    (Antilinear.hom e e f).comp (Antilinear.hom e e g) -
      (Antilinear.hom e e g).comp (Antilinear.hom e e f)
  rw [map_sub,Antilinear.comp,Antilinear.comp]

/-- Representation on the conjugate nilradical. -/
def radicalAction (f : U →ₗ⁅ℂ⁆ Module.End ℂ V) :
    E.image U →ₗ⁅ℂ⁆ Module.End ℂ (E.image V) where
  toLinearMap := Antilinear.hom (E.sub U)
    (Antilinear.hom (E.sub V) (E.sub V)) f.toLinearMap
  map_lie' {x y} := by
    obtain ⟨x,rfl⟩ := (E.sub U).surjective x
    obtain ⟨y,rfl⟩ := (E.sub U).surjective y
    let H := Antilinear.hom (E.sub U) (Antilinear.hom (E.sub V) (E.sub V)) f.toLinearMap
    change H ⁅E.sub U x,E.sub U y⁆ = ⁅H (E.sub U x),H (E.sub U y)⁆
    dsimp only [H]
    rw [← E.sub_bracket,Antilinear.eval,Antilinear.eval,Antilinear.eval]
    exact (congrArg (Antilinear.hom (E.sub V) (E.sub V)) (LieHom.map_lie f x y)).trans
      (end_bracket _ _ _)

theorem radicalAction_apply (f : U →ₗ⁅ℂ⁆ Module.End ℂ V) (x : U) :
    E.radicalAction U V f (E.sub U x) =
      Antilinear.hom (E.sub V) (E.sub V) (f x) :=
  Antilinear.eval (E.sub U) (Antilinear.hom (E.sub V) (E.sub V)) f.toLinearMap x

theorem radicalAction_bracket (f : U →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hf : ∀ x y, (f x y : g) = ⁅(x : g),(y : g)⁆)
    (x : E.image U) (y : E.image V) :
    (E.radicalAction U V f x y : h) = ⁅(x : h),(y : h)⁆ := by
  obtain ⟨x,rfl⟩ := (E.sub U).surjective x
  obtain ⟨y,rfl⟩ := (E.sub V).surjective y
  rw [E.radicalAction_apply,Antilinear.eval,E.sub_val,hf,E.bracket]
  rfl

variable (c : TauCeti.Comodule ℂ B V)
    (hc : V.incl.toLinearMap.rTensor B ∘ₗ c.coact = P.adjoint.coact ∘ₗ V.incl.toLinearMap)
include hc in
theorem image_invariant (k : B →ₐ[ℂ] ℂ) (x : h) (hx : x ∈ E.image V) :
    atPoint k Q.adjoint x ∈ E.image V := by
  change E.symm.lie (atPoint (toConv k).ofConv Q.adjoint x) ∈ V
  rw [E.symm.adjoint]
  let y : V := ⟨E.symm.lie x,hx⟩
  have he := atPoint_natural (γ.point (toConv k)).ofConv V.incl.toLinearMap hc y
  change atPoint (γ.point (toConv k)).ofConv P.adjoint (V.incl.toLinearMap y) ∈ V
  rw [he]
  exact (atPoint _ c y).property

variable [S : Q.Presentation]

/-- The compact coaction restricted to the image. -/
def radicalCoaction (hc : V.incl.toLinearMap.rTensor B ∘ₗ c.coact =
    P.adjoint.coact ∘ₗ V.incl.toLinearMap) : TauCeti.Comodule ℂ B (E.image V) :=
  letI := Q.adjoint
  (subcomoduleOfAlgebraicPoints S.separates Q.adjoint (E.image V).toSubmodule
    (E.image_invariant V c hc)).instComodule

include hc in
theorem radical_adjoint :
    (E.image V).incl.toLinearMap.rTensor B ∘ₗ (E.radicalCoaction V c hc).coact =
      Q.adjoint.coact ∘ₗ (E.image V).incl.toLinearMap :=
  letI := Q.adjoint
  (subcomoduleOfAlgebraicPoints S.separates Q.adjoint (E.image V).toSubmodule
    (E.image_invariant V c hc)).subtype.map_coact

end PairAntiEquiv
end ClassicalFPP
