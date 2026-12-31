import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMovingWalls
import AlgebraicFPP.SpinOrderedImage

/-! The projected long operator in §7.3. We use the regular cocycle
from the dominant order to its opposite through two fixed orders. -/

noncomputable section
open Module Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {M N W U K V Y : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [Module ℂ N] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  {τ : Representation ℂ K V} {η : Representation ℂ K Y}

/-- The change of order is invertible on the multiplicity space alone.
The projection at the source is transported before applying the fixed
part of the intertwiner. -/
def OrderedImage.withSorting {A : U →ₗ[ℂ] W} {P : M →ₗ[ℂ] M} {Q : U →ₗ[ℂ] U}
    (E : OrderedImage τ η (A.comp Q))
    {R : U →ₗ[ℂ] M} (hr : Function.Bijective R)
    {B : M →ₗ[ℂ] N} {C : N →ₗ[ℂ] W} (ha : A = C.comp (B.comp R))
    (hp : R.comp Q = P.comp R)
    {Φ Ψ : Branches} (hc : Factors Φ C) : LongOperator τ η (B.comp P) Φ Ψ :=
  let T := E.source.trans (LinearEquiv.ofBijective R hr)
  { V := E.V
    W := E.W
    L := W
    ρ := E.ρ
    σ := E.σ
    A := E.op
    image := E.image
    R := T.toLinearMap
    R' := T.symm.toLinearMap
    source := .equiv T
    S := E.target.toLinearMap
    S' := E.target.symm.toLinearMap
    target := .equiv E.target
    C := C
    complementary := hc
    factorization := by
      refine E.commute.trans ?_
      apply LinearMap.ext
      intro z
      exact (LinearMap.congr_fun ha (Q (E.source z))).trans
        (congrArg (fun y ↦ C (B y)) (LinearMap.congr_fun hp (E.source z))) }

variable {r : ℕ} {x : Fin r → ℝ} {I : Finset (Fin r)}
    {a b d : Grade r} (T : Operators (line x I))
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- No regularity in a reverse chamber is used. At ties these are
equalities of regular values in the closed forward cone. -/
theorem BlockOrders.cocycle (H : BlockOrders x I a b) (t : Ray)
    (hd : Dominant (line x I t) d) :
    T.operator t d (opposite d) (hd.forward _) =
      (T.operator t b (opposite d) (hd.opposite_forward _)).comp
        ((T.operator t a b (H.fixed t.val)).comp (T.operator t d a (hd.forward _))) := by
  rw [T.cocycle t d b (opposite d) (hd.forward _) (hd.opposite_forward _) (hd.forward _),
    T.cocycle t d a b (hd.forward _) (H.fixed t.val) (hd.forward _)]

variable {m : ℕ} {l : Fin r → ℕ} {h : ℝ} {j : Fin r}
  {Z : Ray → Type} [∀ t, AddCommGroup (Z t)] [∀ t, Module ℂ (Z t)]

/-- The positive image theorem need only be applied in a dominant
order. The idempotent p comes from the zero block. The projection
at the dominant order need only be natural for the sorting map. -/
theorem BlockOrders.plane_intertwiners
    (P : Planes m l x h) (J : FirstDegree l x h j)
    (T : Operators (line x (moving l x h)))
    (H : BlockOrders x (moving l x h) a b)
    (hw : PlaneComparisons l j (moving l x h) T) (hconst : ConstantCrossings T)
    (η : ∀ t, Representation ℂ K (Z t)) (p : T.W a →ₗ[ℂ] T.W a)
    (him : ∀ t d, ∀ hd : Dominant (line x (moving l x h) t) d,
      Respects (fun u v ↦ w (slope (moving l x h)) v < w (slope (moving l x h)) u ∧
        w (line x (moving l x h) t) u < w (line x (moving l x h) t) v) d a →
      finrank ℂ (T.W d) = finrank ℂ (T.W a) ∧
      ∃ q : T.W d →ₗ[ℂ] T.W d,
        (T.operator t d a (hd.forward _)).comp q = p.comp (T.operator t d a (hd.forward _)) ∧
        Nonempty (OrderedImage τ (η t) ((T.operator t d (opposite d) (hd.forward _)).comp q))) :
    Nonempty (Intertwiners x (moving l x h) τ η
      (PlaneFactor l x h j) (Inversion l x h j)) := by
  have h₁ (t : Ray) : Forward (line x (moving l x h) t) a b := H.fixed t.val
  obtain ⟨L⟩ := hconst a b h₁
    (fun u v hc s s' ↦ fixed_crossed_parameters H.internal x s s' u v hc)
  refine ⟨{ source := T.W a
            middle := T.W b
            B := fun t ↦ (T.operator t a b (h₁ t)).comp p
            internal := (L.centralIntegral H.internal).precomp p
            operator := fun t ↦ Classical.choice ?_ }⟩
  obtain ⟨d,hd,hs,ha⟩ := H.at_parameter t.val
  obtain ⟨hdim,q,hq,⟨E⟩⟩ := him t d hd hs
  have hr := PlaneComparisons.sorting (T := T) (d := d) (a := a) hw P J t
    (fun u v e ↦ (hs u v e).1) (hd.forward _) hdim
  exact ⟨E.withSorting hr (BlockOrders.cocycle T H t hd) hq
    (PlaneComparisons.complementary (T := T) (b := b) (d := d) hw t ha (hd.opposite_forward _))⟩

#print axioms BlockOrders.plane_intertwiners
end ClassicalFPP.SectionSeven.SignedOrder
