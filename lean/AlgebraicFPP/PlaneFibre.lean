import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenPlaneCoordinates
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! The compact coefficients of the two-plane induction. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}

/-- The linear functionals on the compact coordinate algebra act on
both rows and on the inducing coefficient. In particular the same
functional differentiates a paired rotation on the two sides. -/
def rowAction (c : TauCeti.Comodule ℂ B M) (a : Dual ℂ B) : End ℂ M :=
  letI := c
  coactComponent a

theorem rowAction_natural (a : Dual ℂ B)
    (f : letI := c; letI := d; Hom ℂ B M L) (v : M) :
    letI := c
    letI := d
    rowAction d a (f v) = f (rowAction c a v) := by
  let _ := c
  let _ := d
  unfold rowAction
  rw [coactComponent_apply, coactComponent_apply, ← f.map_coact_apply,
    LinearMap.tensorComponent_map, LinearMap.comp_id]
  rfl

/-- These identities concern only the two restrictions to the compact
Levi. They are independent of the ambient induction or any of its
constituents. The string projections may vanish on disallowed signs. -/
structure PlaneFibre (l : Fin r → ℕ) (u : V)
    (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X)
    (e : PairedAxes r A) (θ : ℂ) (δ : Representation ℂ G R)
    (b : V →ₗ[ℂ] X →ₗ[ℂ] M) (H : Fin r → End ℂ V)
    (c : TauCeti.Comodule ℂ B M) (d : TauCeti.Comodule ℂ B L) where
  pr : (Fin r → ℤˣ) → (Fin r → ℕ) → L →ₗ[ℂ] R
  separate : ∀ y, (∀ a n, pr a n y = 0) → y = 0
  rotation : Fin r → Dual ℂ B
  source : ∀ i v x, rowAction c (rotation i) (b v x) =
    b (H i v) x + b v (spinWeightOp F e θ i x)
  weight : ∀ i a n y, pr a n (rowAction d (rotation i) y) =
    ((2 * stringWeight l a n i : ℤ) : ℂ) • pr a n y
  reverse : ∀ a : Fin r → ℤˣ, (∏ i, a i) = 1 →
    ∃ (g : B →ₐ[ℂ] ℂ) (P : V ≃ₗ[ℂ] V) (Q : X ≃ₗ[ℂ] X) (D : R ≃ₗ[ℂ] R),
      (∀ v x, atPoint g c (b v x) = b (P v) (Q x)) ∧
      ∀ y, pr a 0 y = D (pr 1 0 (atPoint g d y))
  embed : R →ₗ[ℂ] X
  injective : Function.Injective embed
  spin : ∀ y, embed y ∈ polarization F e (fun _ ↦ θ) Finset.univ
  residual : ∀ g : G, ∃ k : B →ₐ[ℂ] ℂ,
    (∀ y, b u (embed (δ g y)) = atPoint k c (b u (embed y))) ∧
    ∀ z, pr 1 0 (atPoint k d z) = δ g (pr 1 0 z)

namespace PlaneFibre

variable (T : PlaneFibre l u F e θ δ b H c d)

def coefficients :
    letI := c
    letI := d
    Hom ℂ B M L →ₗ[ℂ] (Fin r → ℤˣ) → (Fin r → ℕ) → V →ₗ[ℂ] X →ₗ[ℂ] R := by
  letI := c
  letI := d
  exact { toFun := fun m a n ↦ b.compr₂ (T.pr a n ∘ₗ m.toLinearMap)
          map_add' := by intros; funext a n; ext; simp
          map_smul' := by intros; funext a n; ext; simp }


variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

/-- The coefficient inclusion can be obtained by compact Frobenius
reciprocity. Its surjectivity is unnecessary. -/
def on_copies (U : EvenRow l u) (ht : U.HasTorus H)
    (hs : Function.Surjective (TensorProduct.lift b))
    (p : letI := c; letI := d; Y →ₗ[ℂ] Hom ℂ B M L)
    (hi : Function.Injective p) : PlaneRestriction U F e θ δ Y := by
  letI := c
  letI := d
  refine ⟨T.coefficients.comp p,?_,?_,?_,T.embed,T.injective,T.spin,?_⟩
  · intro s t h
    apply hi
    apply Hom.ext
    intro m
    obtain ⟨z,rfl⟩ := hs m
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul v x =>
      rw [TensorProduct.lift.tmul]
      apply sub_eq_zero.mp
      apply T.separate
      intro a n
      rw [map_sub,sub_eq_zero]
      exact congrArg (fun f ↦ f a n v x) h
  · intro t a n w v hv x i
    have eq := T.weight i a n (p t (b v x))
    rw [rowAction_natural,T.source,ht w v hv i, map_smul, LinearMap.smul_apply,
      map_add,map_smul,map_add,map_smul] at eq
    exact eq
  · intro a ha
    obtain ⟨g,P,Q,D,hg,he⟩ := T.reverse a ha
    refine ⟨P,Q,D,fun t v x ↦ ?_⟩
    have eq := he (p t (b v x))
    have hnat (m : M) : atPoint g d (p t m) = p t (atPoint g c m) :=
      atPoint_natural g (p t).toLinearMap (p t).map_coact m
    rw [hnat,hg] at eq
    exact eq
  · intro t g y
    obtain ⟨k,hk,he⟩ := T.residual g
    have eq := he (p t (b u (T.embed y)))
    have hnat (m : M) : atPoint k d (p t m) = p t (atPoint k c m) :=
      atPoint_natural k (p t).toLinearMap (p t).map_coact m
    rw [hnat,← hk] at eq
    exact eq

#print axioms on_copies

end PlaneFibre
end ClassicalFPP.SectionSeven
