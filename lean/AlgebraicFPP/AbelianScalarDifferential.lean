import ClassicalFPP.FiniteCompactAverage
import ClassicalFPP.PairTensor
import ClassicalFPP.PairSubquotients
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The differential of an irreducible coefficient of an abelian
Lie algebra on which the algebraic group acts trivially. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates B l} [R : M.Presentation]
  (E : Representations.{0} M)

private theorem commutes_compact_of_fixed (X : l)
    (hm : ∀ k : B →ₐ[ℂ] ℂ, atPoint k M.adjoint X = X) :
    ∀ k v, E.action X (E.compactAction k v) = E.compactAction k (E.action X v) := by
  intro k v
  have he (w : E.V) : E.compactAction k w = atPoint (R.point k) E.coaction w :=
    (LinearMap.congr_fun (DFunLike.congr_fun E.action_coaction k) w).symm.trans
      (R.action_apply E.coaction k w)
  rw [he, he, E.atPoint_action, hm]

private theorem central_endomorphism (X : l) (hc : ∀ Y : l, ⁅X,Y⁆ = 0)
    (hm : ∀ k : B →ₐ[ℂ] ℂ, atPoint k M.adjoint X = X) :
    ∃ f : E ⟶ E, linearMap f = E.action X := by
  have hl (Y : l) (v : E.V) : E.action X (E.action Y v) = E.action Y (E.action X v) := by
    have h := congrArg E.action (hc Y)
    rw [LieHom.map_lie, map_zero] at h
    exact sub_eq_zero.mp (LinearMap.congr_fun h v)
  let f : E ⟶ E := GK.ofLinear (X := E) (Y := E) (E.action X)
    (commutes_compact_of_fixed E X hm) hl
  exact ⟨f,rfl⟩

/-- If a compact intertwining space from a finite-dimensional source
is one-dimensional, its unique image is invariant under each central
Lie algebra element fixed by the group. Thus for an abelian Lie
algebra of fixed elements this image must be the whole simple module. -/
theorem finite_of_abelian_multiplicity_one (hi : E.IsIrreducible)
    (hc : ∀ X Y : l, ⁅X,Y⁆ = 0)
    (hm : ∀ (k : B →ₐ[ℂ] ℂ) X, atPoint k M.adjoint X = X)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (c : TauCeti.Comodule ℂ B U)
    (h : letI := c; letI := E.coaction
         Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B U E.V) = 1) :
    FiniteDimensional ℂ E.V := by
  letI := c
  letI := E.coaction
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ B U E.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Nontrivial (TauCeti.Comodule.Hom ℂ B U E.V) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h]; exact Nat.one_pos)
  obtain ⟨f,hf⟩ := exists_ne (0 : TauCeti.Comodule.Hom ℂ B U E.V)
  let D := TauCeti.Comodule.Hom.range f
  have member (v : E.V) : v ∈ D ↔ ∃ x, f x = v := by
    change v ∈ (TauCeti.Comodule.Hom.range f).toSubmodule ↔ _
    rw [TauCeti.Comodule.Hom.range_toSubmodule]
    rfl
  have hs (X : l) (v : E.V) (hv : v ∈ D) : E.action X v ∈ D := by
    obtain ⟨x,rfl⟩ := (member v).mp hv
    obtain ⟨a,ha⟩ := central_endomorphism E X (hc X) (fun k ↦ hm k X)
    let b := toComoduleHom (morphism_intertwines a)
    obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp h (b.comp f)
    have he : z • f x = linearMap a (f x) := DFunLike.congr_fun hz x
    rw [ha] at he
    exact (member _).mpr ⟨z • x, by rw [map_smul, he]⟩
  rcases hi.2 D hs with hd | hd
  · exfalso
    apply hf
    apply TauCeti.Comodule.Hom.toLinearMap_injective
    apply LinearMap.ext
    intro x
    have hx := (member (f x)).mpr ⟨x,rfl⟩
    rw [hd, TauCeti.Subcomodule.mem_bot] at hx
    exact hx
  · apply Module.Finite.of_surjective f.toLinearMap
    intro v
    exact (member v).mp (hd ▸ TauCeti.Subcomodule.mem_top v)

/-- Every central element fixed by the full compact group acts
by a scalar on a finite-dimensional simple pair module. -/
theorem scalar_of_central_fixed [FiniteDimensional ℂ E.V] (hi : E.IsIrreducible)
    (X : l) (hc : ∀ Y : l, ⁅X,Y⁆ = 0) (hm : ∀ k : B →ₐ[ℂ] ℂ, atPoint k M.adjoint X = X) :
    ∃ z : ℂ, ∀ w, E.action X w = z • w := by
  obtain ⟨f,hf⟩ := central_endomorphism E X hc hm
  obtain ⟨z,hz⟩ := finite_endomorphism_scalar E hi f
  rw [hf] at hz
  exact ⟨z, fun w ↦ LinearMap.congr_fun hz w⟩

/-- Scalar action for the entire abelian differential. The coefficient
space may have arbitrary positive finite dimension. -/
theorem abelian_scalar_differential [FiniteDimensional ℂ E.V] (hi : E.IsIrreducible)
    (hc : ∀ X Y : l, ⁅X,Y⁆ = 0)
    (hm : ∀ (k : B →ₐ[ℂ] ℂ) X, atPoint k M.adjoint X = X) :
    ∃ (η : l →ₗ⁅ℂ⁆ ℂ) (f : Module.Dual ℂ E.V), f ≠ 0 ∧
      ∀ X v, E.action X v = η X • v := by
  letI : Nontrivial E.V := hi.1
  obtain ⟨v,hv⟩ := exists_ne (0 : E.V)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  let a := (f v)⁻¹ • f.comp (E.action.toLinearMap.flip v)
  let η : l →ₗ⁅ℂ⁆ ℂ :=
    { a with
      map_lie' := by
        intro X Y
        change a ⁅X,Y⁆ = ⁅a X, a Y⁆
        rw [hc, map_zero, LieRing.of_associative_ring_bracket, mul_comm, sub_self] }
  refine ⟨η, f, fun h ↦ hf (by rw [h]; rfl), fun X w ↦ ?_⟩
  obtain ⟨z,hz⟩ := scalar_of_central_fixed E hi X (hc X) (fun k ↦ hm k X)
  have he : η X = z := by
    change (f v)⁻¹ * f (E.action X v) = z
    rw [hz, map_smul, smul_eq_mul, mul_comm z, inv_mul_cancel_left₀ hf]
  rw [he, hz]

end ClassicalFPP.Representations
