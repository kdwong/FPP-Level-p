import ClassicalFPP.AlgebraicCohomology
import ClassicalFPP.PointRepresentation
import ClassicalFPP.RationalLieAction
import ClassicalFPP.RationalTangent
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

set_option quotPrecheck false

open Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionFour

theorem plane_comp_nonzero_of_equiv
    {G A B X Y D : Type*} [Group G]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup D] [Module ℂ D]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    {dx : Representation ℂ G X} {dy : Representation ℂ G Y}
    (E : σ.Equiv τ) (F : τ.IntertwiningMap dx) (T : dx.IntertwiningMap dy)
    (eval : X →ₗ[ℂ] D) (hF : eval.comp F.toLinearMap ≠ 0)
    (hT : Function.Injective (IntertwiningMap.llcomp σ dx dy T)) : T.comp F ≠ 0 := by
  intro hz
  have hc : T.comp (F.comp E.toIntertwiningMap) = 0 := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun hz (E z)
  have hzero : F.comp E.toIntertwiningMap = 0 :=
    (injective_iff_map_eq_zero _).mp hT _ hc
  apply hF
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := E.toLinearEquiv.surjective z
  have hw : F (E w) = 0 := DFunLike.congr_fun hzero w
  exact (congrArg eval hw).trans (map_zero eval)

theorem plane_pair_action_of_compact_differential
    {B g U : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] {P : GKCoordinates B g} [P.Presentation] (S : Representations P)
    (c : TauCeti.Comodule ℂ B U) (σ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) U)
    (hsep : AlgebraicPointsSeparate B)
    (hσ : ∀ p u, pointRepresentation c p u = σ p u)
    (intertwiner : σ.IntertwiningMap (pointRepresentation S.coaction))
    (D : AlgebraicGroupLieAlgebra ℂ B) (X : g) (hX : P.inclusion D = X)
    (u v : U) (hD : (letI := c; lieAction U D u) = v) :
    S.action X (intertwiner u) = intertwiner v := by
  let F : (pointRepresentation c).IntertwiningMap (pointRepresentation S.coaction) :=
    ⟨intertwiner.toLinearMap, fun p ↦ LinearMap.ext fun z ↦
      (congrArg intertwiner (hσ p z)).trans (intertwiner.isIntertwining _ _ p z)⟩
  let F₀ := (pointHomEquiv hsep c S.coaction).symm F
  letI : TauCeti.Comodule ℂ B U := c
  letI : TauCeti.Comodule ℂ B S.V := S.coaction
  have hAction := LinearMap.congr_fun (S.differential D) (intertwiner u)
  rw [hX] at hAction
  exact hAction.trans ((differential_natural D F₀ u).trans (congrArg intertwiner hD))

theorem plane_contraction_colinear
    {B A U U₁ W : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U₁] [Module ℂ U₁]
    [AddCommGroup W] [Module ℂ W]
    (hsep : AlgebraicPointsSeparate B) (c : TauCeti.Comodule ℂ B A)
    (d : TauCeti.Comodule ℂ B (U₁ ⊗[ℂ] W)) (e : TauCeti.Comodule ℂ B (U ⊗[ℂ] W))
    (τ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) U)
    (σ : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) U₁)
    (ω : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) W)
    (hd : ∀ p z, (pointRepresentation d) p z = (σ.tprod ω) p z)
    (he : ∀ p z, (pointRepresentation e) p z = (τ.tprod ω) p z)
    (F : ((pointRepresentation c).dual.tprod σ).IntertwiningMap τ) :
    let cDual := finiteDual c hsep
    let source :=
      letI := cDual
      letI := d
      TauCeti.Comodule.tensor ℂ B (Module.Dual ℂ A) (U₁ ⊗[ℂ] W)
    let Q := (F.toLinearMap.rTensor W).comp
      (TensorProduct.assoc ℂ (Module.Dual ℂ A) U₁ W).symm.toLinearMap
    (Q.rTensor B).comp source.coact = e.coact.comp Q := by
  intro cDual source Q
  have hPoint (p : WithConv (B →ₐ[ℂ] ℂ)) (φ : Module.Dual ℂ A) (z : U₁ ⊗[ℂ] W) :
      Q (atPoint p.ofConv source (φ ⊗ₜ[ℂ] z)) = (τ.tprod ω) p (Q (φ ⊗ₜ[ℂ] z)) := by
    rw [atPoint_tensor]
    change Q (atPoint p.ofConv cDual φ ⊗ₜ[ℂ] (pointRepresentation d) p z) = _
    rw [hd]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul v w =>
      have hDual : atPoint p.ofConv cDual φ = (pointRepresentation c).dual p φ := by
        ext a
        exact finiteDual_atPoint c hsep p φ a
      change F (atPoint p.ofConv cDual φ ⊗ₜ[ℂ] σ p v) ⊗ₜ[ℂ] ω p w =
        τ p (F (φ ⊗ₜ[ℂ] v)) ⊗ₜ[ℂ] ω p w
      rw [hDual]
      exact congrArg (fun u ↦ u ⊗ₜ[ℂ] ω p w) (F.isIntertwining _ _ p (φ ⊗ₜ[ℂ] v))
  apply colinear_of_algebraicPoints hsep
  intro p z
  change Q (atPoint p source z) = (pointRepresentation e) (toConv p) (Q z)
  rw [he]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul φ z => exact hPoint (toConv p) φ z

end ClassicalFPP.SectionFour
