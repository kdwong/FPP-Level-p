import ClassicalFPP.AlgebraicKnappSteinChain
import ClassicalFPP.SectionFourTrivialIntermediateComparison

/-! Changes of the rank-one normalizing scalars in a product. -/

noncomputable section
open CategoryTheory

set_option autoImplicit false

namespace ClassicalFPP.AlgebraicKnappSteinFamily

universe u
variable {A g Λ : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {n : ℕ}
    {Y : Λ → Option (Fin (n + 1)) → Representations.{u} P}
    (F : AlgebraicKnappSteinFamily Y)
    (r : ∀ v, Y v none ⟶ Y v none)
    (h : ∀ v i, F.regular v none (some i))
    (ha : ∀ v (i : Fin n), F.regular v (some i.castSucc) (some i.succ))

local notation "last₀" => some (Fin.last n)
local notation "B" => (fun v ↦ r v ≫ F.operator v none (some 0) (h v 0))
local notation "W" v:max i:max =>
  (F.operator v (some (Fin.castSucc i)) (some (Fin.succ i)) (ha v i))
local notation "long" v:max i:max => (r v ≫ F.operator v none (some i) (h v i))

/-- A nonzero long image after selection implies nonvanishing at
every adjacent step. This includes singular reducibility parameters. -/
theorem adjacent_ne_zero
    (ht : ∀ v i, F.regular v (some i) last₀)
    (hne : ∀ v, long v (Fin.last n) ≠ 0) (v : Λ) (i : Fin n) : W v i ≠ 0 := by
  intro he
  apply hne v
  rw [F.cocycle v none (some i.succ) last₀ (h v i.succ) (ht v i.succ),
    F.cocycle v none (some i.castSucc) (some i.succ) (h v i.castSucc) (ha v i),
    he]
  simp

variable (C : ∀ v, ∀ i : Fin n, Y v (some i.castSucc) ⟶ Y v (some i.succ))
    (hc : ∀ v i, ∃ z : ℂ, z ≠ 0 ∧ C v i = z • F.operator v
      (some i.castSucc) (some i.succ) (ha v i))

include hc in
/-- The product through any initial segment differs from the
selected standard operator by a single nonzero scalar. -/
theorem initialProduct_proportional (v : Λ) (i : Fin (n + 1)) :
    ∃ z : ℂ, z ≠ 0 ∧ initialProduct Y B C v i = z • long v i := by
  induction i using Fin.induction with
  | zero =>
    exact ⟨1, one_ne_zero, by rw [initialProduct, wallProduct_same, Category.comp_id, one_smul]⟩
  | succ i ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨w, hw, hC⟩ := hc v i
    refine ⟨z * w, mul_ne_zero hz hw, ?_⟩
    unfold initialProduct at he ⊢
    rw [wallProduct_add Y C v 0 i.castSucc i.succ (Fin.zero_le _) (Nat.le_succ i.val),
      wallProduct_adjacent, ← Category.assoc, he, hC, Linear.smul_comp, Linear.comp_smul,
      smul_smul, Category.assoc, ← F.cocycle v none (some i.castSucc) (some i.succ)
        (h v i.castSucc) (ha v i) (h v i.succ)]

include hc in
/-- The quotient kernel is invariant under the changes of scalar. -/
theorem initialProduct_selected_kernel
    (v : Λ) (hne : long v (Fin.last n) ≠ 0) :
    initialProduct Y B C v (Fin.last n) ≠ 0 ∧
    (Representations.linearMap (initialProduct Y B C v (Fin.last n))).ker =
      (Representations.linearMap (long v (Fin.last n))).ker := by
  obtain ⟨z, hz, he⟩ := F.initialProduct_proportional r h ha C hc v (Fin.last n)
  rw [he, Representations.linearMap_smul]
  refine ⟨smul_ne_zero hz hne, ?_⟩
  ext y
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero, hz, false_or]

end ClassicalFPP.AlgebraicKnappSteinFamily

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    {X Y : Representations.{0} P} {U V : Representations.{0} Q}

theorem RestrictsToOperator.smul {a : X ⟶ Y} {m : U ⟶ V}
    {r : X.V →ₗ[ℂ] U.V} {s : Y.V →ₗ[ℂ] V.V}
    (h : RestrictsToOperator X Y U V a m r s) (z : ℂ) :
    RestrictsToOperator X Y U V (z • a) (z • m) r s := by
  intro u
  rw [Representations.linearMap_smul, Representations.linearMap_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, h u]

end ClassicalFPP.SectionFour
