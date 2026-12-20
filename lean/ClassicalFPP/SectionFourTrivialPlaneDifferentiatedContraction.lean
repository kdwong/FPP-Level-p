import ClassicalFPP.SectionFourPlaneDetection
import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.RationalLieAction
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Matrix Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

open RealPlane

/-- A surjective tensor contraction transports the differentiated
action to the lower tensor. -/
theorem plane_lowerTensor_differential
    {B U W V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [LieRingModule compactLie V] [LieModule ℂ compactLie V]
    (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B symmetricTracefree)
    (d : TauCeti.Comodule ℂ B (V ⊗[ℂ] W))
    (e : TauCeti.Comodule ℂ B (U ⊗[ℂ] W))
    (F : Module.Dual ℂ symmetricTracefree ⊗[ℂ] V →ₗ[ℂ] U) (hF : Function.Surjective F)
    (hFcol :
      letI := finiteDual c hB
      letI := d
      let c₀ := TauCeti.Comodule.tensor ℂ B (Module.Dual ℂ symmetricTracefree) (V ⊗[ℂ] W)
      let Q := (F.rTensor W).comp
        (TensorProduct.assoc ℂ (Module.Dual ℂ symmetricTracefree) V W).symm.toLinearMap
      (Q.rTensor B).comp c₀.coact = e.coact.comp Q)
    (X : compactLie) (D : AlgebraicGroupLieAlgebra ℂ B)
    (hα : ∀ Y, (letI := c; lieAction symmetricTracefree D Y) = ⁅X,Y⁆)
    (hβ : ∀ v w, (letI := d; lieAction (V ⊗[ℂ] W) D (v ⊗ₜ[ℂ] w)) =
      ⁅X,v⁆ ⊗ₜ[ℂ] w)
    (hF' : ∀ φ v, F (((-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap)) φ) ⊗ₜ[ℂ] v) +
      F (φ ⊗ₜ[ℂ] ⁅X,v⁆) = ⁅X,F (φ ⊗ₜ[ℂ] v)⁆) :
    ∀ u w, (letI := e; lieAction (U ⊗[ℂ] W) D (u ⊗ₜ[ℂ] w)) =
      ⁅X,u⁆ ⊗ₜ[ℂ] w := by
  let c' := finiteDual c hB
  letI := c'
  letI := d
  let c₀ := TauCeti.Comodule.tensor ℂ B (Module.Dual ℂ symmetricTracefree) (V ⊗[ℂ] W)
  letI := c₀
  letI := e
  let Q := (F.rTensor W).comp
    (TensorProduct.assoc ℂ (Module.Dual ℂ symmetricTracefree) V W).symm.toLinearMap
  let Q' : TauCeti.Comodule.Hom ℂ B _ _ := ⟨Q,hFcol⟩
  have hDint (φ : Module.Dual ℂ symmetricTracefree) :
      lieAction (Module.Dual ℂ symmetricTracefree) D φ =
        -((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ) := by
    apply LinearMap.ext
    intro Y
    have hd := finiteDual_differential c hB D φ Y
    change lieAction (Module.Dual ℂ symmetricTracefree) D φ Y =
      -φ (letI := c; lieAction symmetricTracefree D Y) at hd
    rw [hα] at hd
    exact hd
  intro u w
  obtain ⟨z,rfl⟩ := hF u
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add,lie_add, TensorProduct.add_tmul] using congrArg₂ (· + ·) hx hy
  | tmul φ v =>
    have hTensor : lieAction (Module.Dual ℂ symmetricTracefree ⊗[ℂ] (V ⊗[ℂ] W))
        D (φ ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      (lieAction (Module.Dual ℂ symmetricTracefree) D φ ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) +
        (φ ⊗ₜ[ℂ] lieAction (V ⊗[ℂ] W) D (v ⊗ₜ[ℂ] w)) :=
      differential_tensor D φ (v ⊗ₜ[ℂ] w)
    have happly (f : Module.Dual ℂ symmetricTracefree) (z : V) :
        Q (f ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] w)) = F (f ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] w := rfl
    have h : lieAction (U ⊗[ℂ] W) D (Q (φ ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))) =
        Q (lieAction (Module.Dual ℂ symmetricTracefree ⊗[ℂ] (V ⊗[ℂ] W))
          D (φ ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))) := differential_natural D Q' _
    simp only [hTensor, hDint, hβ, map_add, happly] at h
    rw [← TensorProduct.add_tmul] at h
    exact h.trans (congrArg (fun a : U ↦ a ⊗ₜ[ℂ] w) (hF' φ v))

/-- The contraction of the raised model is surjective by irreducibility
of the lower differentiated action. It commutes with both actions. -/
theorem planeSource_contraction_with_differential
    {K U : Type*} [Group K] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U] [LieModule.IsIrreducible ℂ compactLie U]
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K U)
    (k : ℕ) (hk : k ≠ 0) (u : U)
    (Pu : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (σ : Representation ℂ K (targetSubmodule (k : ℂ) u))
    (hσ : ∀ g z, (σ g z).val = (α.tprod τ) g z.val) :
    ∃ F : (α.dual.tprod σ).IntertwiningMap τ, Function.Surjective F ∧
      ∀ (X : compactLie) φ z,
        F ((-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ)) ⊗ₜ[ℂ] z) +
        F (φ ⊗ₜ[ℂ] ⁅X,z⁆) = ⁅X,F (φ ⊗ₜ[ℂ] z)⁆ := by
  let P := targetSubmodule (k : ℂ) u
  let E := TensorProduct.comm ℂ symmetricTracefree U
  let B := E.toLinearMap.comp P.incl.toLinearMap
  let F := TensorProduct.lift
    (((LinearMap.llcomp ℂ P (U ⊗[ℂ] symmetricTracefree) U).flip B).comp LinearMap.tensorComponent)
  have happly (φ : Module.Dual ℂ symmetricTracefree) (z : P) :
      F (φ ⊗ₜ[ℂ] z) = LinearMap.tensorComponent φ (E z.val) := rfl
  have hcov (g : K) (φ : Module.Dual ℂ symmetricTracefree) (z : symmetricTracefree ⊗[ℂ] U) :
      LinearMap.tensorComponent (α.dual g φ) (E ((α.tprod τ) g z)) =
        τ g (LinearMap.tensorComponent φ (E z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      simp only [E, Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.comm_tmul,
        LinearMap.tensorComponent_tmul, map_smul, Representation.dual_apply,
        Module.Dual.transpose_apply, LinearMap.comp_apply]
      rw [Representation.inv_self_apply]
  let T : (α.dual.tprod σ).IntertwiningMap τ := ⟨F,fun g ↦ by
    apply TensorProduct.ext'
    intro φ z
    change F ((α.dual g φ) ⊗ₜ[ℂ] σ g z) = τ g (F (φ ⊗ₜ[ℂ] z))
    rw [happly,happly,hσ]
    exact hcov g φ z.val⟩
  have hLie (X : compactLie) (φ : Module.Dual ℂ symmetricTracefree)
      (z : symmetricTracefree ⊗[ℂ] U) :
      LinearMap.tensorComponent (-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ)) (E z) +
        LinearMap.tensorComponent φ (E ⁅X,z⁆) = ⁅X,LinearMap.tensorComponent φ (E z)⁆ := by
    induction z using TensorProduct.induction_on with
    | zero =>
      have hz := lie_zero (M := symmetricTracefree ⊗[ℂ] U) X
      simp only [hz, map_zero, lie_zero, add_zero]
    | add x y hx hy =>
      have hs : ⁅X, x + y⁆ = ⁅X, x⁆ + ⁅X, y⁆ := lie_add X x y
      rw [hs]
      simp only [map_add, lie_add]
      rw [add_add_add_comm, hx, hy]
    | tmul X₀ u₀ =>
      have hs : ⁅X, X₀ ⊗ₜ[ℂ] u₀⁆ = (⁅X, X₀⁆ ⊗ₜ[ℂ] u₀) + (X₀ ⊗ₜ[ℂ] ⁅X, u₀⁆) :=
        TensorProduct.LieModule.lie_tmul_right X X₀ u₀
      have hcomm (Y : symmetricTracefree) (z : U) : E (Y ⊗ₜ[ℂ] z) = z ⊗ₜ[ℂ] Y := rfl
      have hneg : (-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ)) X₀ =
          -φ ⁅X, X₀⁆ := rfl
      rw [hs]
      simp only [map_add, hcomm, LinearMap.tensorComponent_tmul, hneg, neg_smul, lie_smul] <;> abel
  have hT (X : compactLie) (φ : Module.Dual ℂ symmetricTracefree) (z : P) :
      T ((-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ)) ⊗ₜ[ℂ] z) +
      T (φ ⊗ₜ[ℂ] ⁅X,z⁆) = ⁅X,T (φ ⊗ₜ[ℂ] z)⁆ := hLie X φ z.val
  let L : LieSubmodule ℂ compactLie U :=
    { toSubmodule := F.range
      lie_mem := by
        intro X y hy
        obtain ⟨z,rfl⟩ := hy
        change ⁅X, F z⁆ ∈ F.range
        induction z using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, lie_zero]
          exact F.range.zero_mem
        | add x y hx hy => simpa only [map_add, lie_add] using F.range.add_mem hx hy
        | tmul φ z =>
          exact ⟨(-((LieModule.toEnd ℂ compactLie symmetricTracefree X).dualMap φ)) ⊗ₜ[ℂ] z +
            φ ⊗ₜ[ℂ] ⁅X,z⁆, (F.map_add _ _).trans (hT X φ z)⟩ }
  have hL : L ≠ ⊥ := by
    intro h
    let z : P := ⟨targetHighest (k : ℂ) u,LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
    have hF (φ : Module.Dual ℂ symmetricTracefree) : LinearMap.tensorComponent φ (E z.val) = 0 := by
      have hz : F (φ ⊗ₜ[ℂ] z) ∈ L := ⟨_,rfl⟩
      rw [h, LieSubmodule.mem_bot] at hz
      exact (happly φ z).symm.trans hz
    have hz₀ : E z.val = 0 := by
      apply CompactHecke.tensor_eq_of_components
      intro φ
      rw [hF, map_zero]
    obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one ℂ Pu.ne_zero
    exact targetHighest_ne_zero ψ (Nat.cast_ne_zero.mpr hk) u (by rw [hψ]; exact one_ne_zero)
      (E.injective (by simpa only [map_zero] using hz₀))
  have htop : L = ⊤ := (eq_bot_or_eq_top L).resolve_left hL
  exact ⟨T,fun u ↦ show u ∈ L from by rw [htop]; trivial,hT⟩

end ClassicalFPP.SectionFour
